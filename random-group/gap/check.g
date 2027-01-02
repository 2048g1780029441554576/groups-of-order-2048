# Read after a generated file: confluence, order and layers of every group.
RandomGroupCheck := function(rows,order)
    local i,g,row,dims;
    for i in [1..Length(rows)] do
        row := rows[i];
        if IsList(row[1]) then dims := row[1];
        elif Length(row)=5 then dims := row{[1..3]};
        else dims := Filtered(row{[1,2]},k->k>0); fi;
        g := RandomGroup(i);
        if not IsPcGroup(g) or Size(g)<>order
           or List(PCentralSeries(g,2),Size)<>List([0..Length(dims)],k->2^Sum(dims{[k+1..Length(dims)]}))
           then Error("group ",i); fi;
    od;
    Print("OK ",order," ",Length(rows),"\n");
end;;
RandomGroupCheck(RandomGroupData,RandomGroupOrder);;
QUIT;
