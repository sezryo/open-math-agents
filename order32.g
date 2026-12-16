if LoadPackage("smallgrp") <> true then Error("SmallGrp is required"); fi;
SizeScreen([4096,24]);;
chars := "0123456789abcdefghijklmnopqrstuv";;
PrintProducts32 := function(grp)
    local el, x;
    el := Concatenation([One(grp)], Filtered(AsList(grp), y -> y <> One(grp)));
    for x in el do
        Print(List(el, y -> chars[Position(el, x*y)]), "\n");
    od;
end;;
for index in [1..NumberSmallGroups(32)] do
    PrintProducts32(SmallGroup(32,index));
od;
QUIT;
