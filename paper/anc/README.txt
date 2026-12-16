When do groups of order 2^m form a majority?
Yve (Yiwei) Meng
Computations and optional Lean checks

Finite calculation
------------------
Run the following in this directory with Python 3.10 or later.

    python3 -I verify.py

The calculation needs only the standard library and the two local data
files census.txt and actions.txt. No network access or other software is
needed. A reference run on Linux with CPython 3.14 took about a minute
and used about 200 MiB of memory. The final line should be

    All checks through m = 1023 passed.

The program uses integers and exact fractions. It checks the SHA-256
digests of both data files before starting. The printed bounds include
upward rounding. Definitions, the proofs of the inequalities, the input
sources and the rounding rules appear in the paper.

Guide to verify.py
------------------
  Section 3       lower, rank_count, ratios, previous_rank, pure_bound
  Sections 4-5    broad, bin_bound, quotient_caps
  Sections 6-7    extra, check_support, frobenius
  Section 8       normal_three, normal_other, prime_small, prime_moving
  Section 9       solvable4, nonsolvable4, four
  Section 10      certify_strip
  Section 11      mixed, many_orders, initial, interval, main
  Appendix A      log_up, log_down, relative, root_ceiling, scaled

GAP data
--------
The shipped data were generated with GAP 4.16.1 and SmallGrp 1.7.0.
The scripts load SmallGrp explicitly. The simple group calculation
also uses PrimGrp. Some distributions split the SmallGrp data into
multiple packages. Install the data covering all orders through 2000
and order 2187. For example, the Ubuntu packages include gap-smallgrp,
gap-smallgrp-extra and gap-primgrp. The two supplied text files suffice
for the Python verifier without GAP.

To regenerate the data without overwriting either input, run

    gap -A -q -b --quitonbreak census.g > regenerated.txt
    cmp census.txt regenerated.txt
    gap -A -q -b --quitonbreak actions.g > regenerated-actions.txt
    cmp actions.txt regenerated-actions.txt

The orbit computation took about eleven minutes in a reference run.
census.txt contains group counts for orders 1 through 2000 and 2187,
then the simple group and automorphism group orders used in Section 5.
actions.txt contains the sums of orbit counts for orders 1 through 128
that are powers of two, two population counts at order 128 and the sum
of the abelianization orders at order 256. The counts of groups of
order 19683 and the rank data at order 1024 are specified in verify.py
with the other inputs. See Appendix A for their sources.

Optional arithmetic check in Lean
---------------------------------
Estimates.lean is a separate check of the cubic estimate in Section 6
and the polynomial comparisons in the infinite range in Section 10.
It does not call Python or depend on the data files. It was checked with
Lean 4.33.1 and Mathlib at 0df444a360eaa60ab8c11dca51a86af692955474.
From a project with this Mathlib version already built, run

    lake env lean -DwarningAsError=true /absolute/path/to/anc/Estimates.lean

The ten axiom reports list only propext, Classical.choice and Quot.sound.
This file covers the indicated inequalities. The group theory, the
translation to the bounds and the census inputs require separate review.
