# Recreate the GAP data in census.txt.
# GAP 4.16.1, SmallGrp 1.7.0. Run with gap -A -q -b --quitonbreak census.g.
if LoadPackage("smallgrp") <> true then Error("SmallGrp is required"); fi;
if LoadPackage("primgrp") <> true then Error("PrimGrp is required"); fi;
SizeScreen([4096, 24]);;
for n in [1..2000] do
    Print(n, " ", NumberSmallGroups(n), "\n");
od;
Print("G 2187 ", NumberSmallGroups(2187), "\n");
# A simple group with odd part u < 1024 has order < 1024^2.
aut := [];;
for t in SimpleGroupsIterator(60, 1024^2-1) do
    n := Size(t);
    if n / 2^PValuation(n, 2) < 1024 then
        Add(aut, [n, Size(AutomorphismGroup(t))]);
    fi;
od;
Sort(aut);;
for pair in aut do
    Print("S ", pair[1], " ", pair[2], "\n");
od;
QUIT;
