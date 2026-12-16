# Regenerate actions.txt using GAP 4.16.1 and SmallGrp 1.7.0.
# gap -A -q -b --quitonbreak actions.g > rebuilt-actions.txt
# The default GAP automorphism algorithm takes several minutes at order 128.
if LoadPackage("smallgrp") <> true then Error("SmallGrp is required"); fi;
SizeScreen([4096,24]);;
CountCharacters := function(G)
    local f, B, alpha;
    f := NaturalHomomorphismByNormalSubgroup(G, DerivedSubgroup(G));
    B := Image(f);
    if Size(B) = 1 then
        return 1;
    fi;
    # Count on B instead of its dual by the fixed point formula.
    alpha := function(x, aut)
        return Image(f, Image(aut, PreImagesRepresentative(f, x)));
    end;
    return Length(OrbitsDomain(AutomorphismGroup(G), AsList(B), alpha));
end;;
highRank := 0;;
nonElementary := 0;;
for a in [0..7] do
    total := 0;
    for j in [1..NumberSmallGroups(2^a)] do
        G := SmallGroup(2^a,j);
        total := total + CountCharacters(G);
        if a = 7 then
            if RankPGroup(G) >= 5 then highRank := highRank+1; fi;
            if Exponent(G/DerivedSubgroup(G)) > 2 then
                nonElementary := nonElementary+1;
            fi;
        fi;
    od;
    Print(a, " ", total, "\n");
od;
Print("7.ranks ", highRank, "\n");
Print("7.exponents ", nonElementary, "\n");
total := 0;;
for j in [1..NumberSmallGroups(256)] do
    G := SmallGroup(256,j);
    total := total + Index(G, DerivedSubgroup(G));
od;
Print("8.abelianizations ", total, "\n");
QUIT;
