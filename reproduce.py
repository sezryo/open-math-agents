#!/usr/bin/env python3
"""Local reproduction checks for Meng's dyadic group-counting manuscript."""
import argparse
import hashlib
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tarfile
import tempfile

ROOT = Path(__file__).resolve().parent
PAPER = ROOT / "paper"
BASENAME = "Meng-Dyadic-Groups"
ARCHIVE = BASENAME + "-arXiv.tar.gz"
PDF = BASENAME + ".pdf"
FC_COMMIT = "9097e2f90e66d2f6244209cb1c07f7120d17ec53"
MATHLIB_COMMIT = "0df444a360eaa60ab8c11dca51a86af692955474"
STATEMENT_SHA = "cc9cd793eb64f7bba5c70d5a0b1cdc08f6efb89eead9c08bfefe8b8bf331b3f3"
SOURCE_FILES = {"main.tex", "anc/README.txt", "anc/Estimates.lean", "anc/census.g",
                "anc/census.txt", "anc/actions.g", "anc/actions.txt", "anc/verify.py"}


def require(condition, message):
    if not condition:
        raise ValueError(message)


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def manifest(directory):
    paths = set()
    for line in (directory / "SHA256SUMS").read_text(encoding="utf-8").splitlines():
        expected, name = line.split("  ", 1)
        path = directory / name
        require(name not in paths and path.resolve().is_relative_to(directory)
                and path.is_file() and not path.is_symlink(), f"Unexpected path {name}")
        require(digest(path) == expected, f"Digest mismatch for {name}")
        paths.add(name)
    return paths


def check():
    names = manifest(ROOT)
    require({"paper/" + n for n in SOURCE_FILES} <= names, "Source manifest incomplete")
    require(manifest(PAPER) == {PDF, ARCHIVE}, "Paper manifest incomplete")
    with tarfile.open(PAPER / ARCHIVE, "r:gz") as archive:
        members = archive.getmembers()
        require(len(members) == len(SOURCE_FILES) and
                {m.name for m in members} == SOURCE_FILES, "Unexpected archive members")
        for m in members:
            path = PAPER / m.name
            require(m.isfile() and m.size == path.stat().st_size, f"Bad member {m.name}")
            require(archive.extractfile(m).read() == path.read_bytes(),
                    f"Archive differs from {m.name}")
    print(f"Verified {len(names)} release digests and {len(SOURCE_FILES)} source files.",
          flush=True)


def run(args, cwd=ROOT, env=None):
    return subprocess.run(args, cwd=cwd, check=True, stdout=subprocess.PIPE, env=env).stdout


def compare(command, transcript, cwd=ROOT):
    print(f"Checking {transcript} ...", flush=True)
    actual = run(command, cwd)
    expected = (ROOT / transcript).read_bytes()
    if actual.splitlines() != expected.splitlines():
        raise ValueError(f"Output differs from {transcript}. Run the command separately to inspect it.")
    print(f"Matched {transcript}", flush=True)


def python_check(script, result):
    compare([sys.executable, "-IB", script], "results/" + result + ".txt")


def lean(fc):
    fc = fc.resolve()
    for project, commit in ((fc, FC_COMMIT), (fc / ".lake/packages/mathlib", MATHLIB_COMMIT)):
        head = run(["git", "rev-parse", "HEAD"], project).decode().strip()
        require(head == commit, f"Expected {commit} in {project}")
    require(digest(fc / "FormalConjectures/ErdosProblems/1160.lean") == STATEMENT_SHA,
            "Formal Conjectures statement file has changed")
    version = run(["lake", "env", "lean", "--version"], fc).decode()
    require("version 4.33.1," in version, f"Unexpected Lean version {version}")
    for src, result in (("paper/anc/Estimates.lean", "estimates"),
                        ("CoordinateChange.lean", "coordinates"),
                        ("Rates.lean", "rates"), ("DyadicBridge.lean", "bridge")):
        compare(["lake", "env", "lean", "-DwarningAsError=true", ROOT / src],
                f"results/paper-{result}.txt", fc)


def rebuild():
    print("Rebuilding in a temporary directory ...", flush=True)
    with tempfile.TemporaryDirectory() as directory:
        tree = Path(directory)
        (tree / "results").mkdir()
        shutil.copy2(ROOT / "results/paper.txt", tree / "results")
        shutil.copytree(PAPER, tree / "paper")
        for name in (ARCHIVE, PDF):
            (tree / "paper" / name).unlink()
        env = dict(os.environ, SOURCE_DATE_EPOCH="1797379200")
        subprocess.run(["bash", "build.sh"], cwd=tree / "paper", env=env, check=True)
        for name in (ARCHIVE, PDF):
            require(digest(tree / "paper" / name) == digest(PAPER / name),
                    f"Rebuilt {name} differs. Check the tool versions in REPRODUCE.md.")
    print("Both rebuilt files are byte-identical.", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true", help="verify files only (default)")
    parser.add_argument("--numeric", action="store_true", help="run three Python calculations")
    parser.add_argument("--direct", action="store_true", help="repeat the large-index test with C17")
    parser.add_argument("--gap", action="store_true", help="regenerate the GAP data and compare")
    parser.add_argument("--lean", type=Path, metavar="FC", help="use the built Formal Conjectures tree FC")
    parser.add_argument("--pdf", action="store_true", help="rebuild in a temporary directory")
    args = parser.parse_args()
    check()
    if args.numeric:
        python_check("paper/anc/verify.py", "paper")
        python_check("check-boundary.py", "paper-boundary")
        python_check("check-order32.py", "orbits32")
    if args.direct:
        python_check("check-paper.py", "paper-direct")
    if args.gap:
        for src, output in (("paper/anc/census.g", "paper/anc/census.txt"),
                            ("order32.g", "results/order32.txt"),
                            ("paper/anc/actions.g", "paper/anc/actions.txt")):
            compare(["gap", "-A", "-q", "-b", "--quitonbreak", src], output)
    if args.lean:
        lean(args.lean)
    if args.pdf:
        rebuild()


if __name__ == "__main__":
    try:
        main()
    except (ValueError, OSError, tarfile.TarError, subprocess.CalledProcessError) as exc:
        raise SystemExit(f"Verification failed. {exc}")
