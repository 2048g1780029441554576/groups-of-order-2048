# Each row describes one group by a power-commutator presentation.
# Bit t-1 of a number stands for a generator x_t, the product is in normal form.

RandomGroupWord := function(x,v,shift)
    return Product(Filtered([1..Length(x)-shift],t->QuoInt(v,2^(t-1)) mod 2=1),
                   t->x[t+shift],x[1]^0);
end;;

# dims: dimensions of the layers, pow: x_i^2, com: [x_j,x_i] for i<j, row by row in i.
RandomGroupPC := function(dims,pow,com)
    local m,f,x,c,i,j,k;
    m := Sum(dims);
    f := FreeGroup(IsSyllableWordsFamily,m);
    x := GeneratorsOfGroup(f);
    c := SingleCollector(f,List(x,u->2));
    k := 0;
    for i in [1..m] do
        if pow[i]<>0 then SetPower(c,i,RandomGroupWord(x,pow[i],0)); fi;
        for j in [i+1..m] do
            k := k+1;
            if com[k]<>0 then SetConjugate(c,j,i,x[j]*RandomGroupWord(x,com[k],0)); fi;
        od;
    od;
    if k<>Length(com) or not IsConfluent(c) then Error("bad presentation"); fi;
    return GroupByRws(c);
end;;

# Rows [d,e,rel] (at most two layers) and [d,e,h,rel,extra] (three layers).
# rel: x_i^2 for i<=d, then [x_j,x_i] for i<j<=d, as words in the later layers.
# extra: for each generator w of the second layer [w,x_1],...,[w,x_d], w^2.
RandomGroupFromRow := function(row)
    local d,e,h,rel,extra,m,pow,com,at,i,j,k;
    if IsList(row[1]) then return CallFuncList(RandomGroupPC,row); fi;
    d := row[1]; e := row[2]; h := 0; rel := row[3]; extra := [];
    if Length(row)=5 then h := row[3]; rel := row[4]; extra := row[5]; fi;
    m := d+e+h;
    pow := List([1..m],i->0);
    com := List([1..m*(m-1)/2],i->0);
    at := function(i,j) return (i-1)*m-i*(i-1)/2+j-i; end;
    k := 0;
    for i in [1..d] do k := k+1; pow[i] := rel[k]*2^d; od;
    for i in [1..d] do for j in [i+1..d] do k := k+1; com[at(i,j)] := rel[k]*2^d; od; od;
    k := 0;
    if h>0 then
        for j in [d+1..d+e] do
            for i in [1..d] do k := k+1; com[at(i,j)] := extra[k]*2^(d+e); od;
            k := k+1; pow[j] := extra[k]*2^(d+e);
        od;
    fi;
    return RandomGroupPC(Filtered([d,e,h],i->i>0),pow,com);
end;;
