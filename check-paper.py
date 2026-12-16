#!/usr/bin/env python3
"""Recheck the large-index inequality by direct enumeration in C.

This checks all the inputs of verify.py's check_support. It relies on
verify.py for the input rows and does not rerun the rest of the proof.
Use Python 3.10 or later and a C17 compiler named cc.
"""
from importlib.util import module_from_spec, spec_from_file_location
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory


def main():
    here = Path(__file__).resolve().parent
    spec = spec_from_file_location("bounds", here / "paper/anc/verify.py")
    proof = module_from_spec(spec)
    spec.loader.exec_module(proof)
    with TemporaryDirectory() as temp:
        binary = Path(temp) / "check"
        inputs = Path(temp) / "rows"
        subprocess.run(["cc", "-std=c17", "-O3", "-Wall", "-Wextra", "-Werror",
                        here / "check-paper.c", "-o", binary], check=True)
        with inputs.open("w", encoding="ascii") as rows:
            def collect(b, t, steps, omega, allowance):
                print(b, t, steps, omega, allowance, file=rows)
                return True

            proof.check_support = collect
            for m in range(41, 1024):
                gamma = proof.ratios(m)
                if m <= 64:
                    strips = [3, 5] if m >= 45 else [5]
                else:
                    strips = range(3 if m < 192 else 2, m + 2)
                for r in strips:
                    proof.certify_strip(m, r, gamma, proof.ceildiv(m * m, 50))
        proof.require(proof.STATS["all_ranks"] == proof.STATS["small_only"] == 0)
        with inputs.open("rb") as rows:
            subprocess.run([binary], stdin=rows, check=True)


if __name__ == "__main__":
    main()
