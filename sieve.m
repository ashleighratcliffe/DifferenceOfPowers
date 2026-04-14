function int(gens)
genint:=[];
Z := Integers();
for i in [1..#gens] do
gen:=gens[i];
den:=Denominator(gen[2]);
x:=den*gen[1];
y:=den*gen[2];
z:=den*gen[3];   
 x1   := Z!x;
    y1   := Z!y;
    z1   := Z!z;
Append(~genint,[x1,y1,z1]);
end for;

return genint;
end function;

function Sieve(a,b,c)
a := Integers()!a;
b := Integers()!b;
c := Integers()!c;
E1:=EllipticCurve([0,0,0,a*b*c^2,0]);
E2:=EllipticCurve([0,0,0,a*b^2*c,0]);
E3:=EllipticCurve([0,0,0,a^2*b*c,0]);
ge1:=Generators(E1);
ge1int:=int(ge1);
ge2:=Generators(E2);
ge2int:=int(ge2);
ge3:=Generators(E3);
ge3int:=int(ge3);
solve:=false;
                                          
for pc in [2..50] do                                            
p:=NthPrime(pc);      
if GCD(p,a*b*c) ne 1 then
continue;
end if;


if #ge1int eq 1 then
"error: not enough generators";
elif #ge1int eq 2 then
list1:=listmodp2(ge1int[1,1],ge1int[1,2],ge1int[1,3],ge1int[2,1],ge1int[2,2],ge1int[2,3],a*b*c^2,0,p);
elif #ge1int eq 3 then
list1:=listmodp3(ge1int[1,1],ge1int[1,2],ge1int[1,3],ge1int[2,1],ge1int[2,2],ge1int[2,3],ge1int[3,1],ge1int[3,2],ge1int[3,3],a*b*c^2,0,p);
elif #ge1int eq 4 then
list1:=listmodp4(ge1int[1,1],ge1int[1,2],ge1int[1,3],ge1int[2,1],ge1int[2,2],ge1int[2,3],ge1int[3,1],ge1int[3,2],ge1int[3,3],ge1int[4,1],ge1int[4,2],ge1int[4,3],a*b*c^2,0,p);
else "error: too many generators";
end if;

if #ge2int eq 1 then
"error: not enough generators";
elif #ge2int eq 2 then
list2:=listmodp2(ge2int[1,1],ge2int[1,2],ge2int[1,3],ge2int[2,1],ge2int[2,2],ge2int[2,3],a*b^2*c,0,p);
elif #ge2int eq 3 then
list2:=listmodp3(ge2int[1,1],ge2int[1,2],ge2int[1,3],ge2int[2,1],ge2int[2,2],ge2int[2,3],ge2int[3,1],ge2int[3,2],ge2int[3,3],a*b^2*c,0,p);
elif #ge2int eq 4 then
list2:=listmodp4(ge2int[1,1],ge2int[1,2],ge2int[1,3],ge2int[2,1],ge2int[2,2],ge2int[2,3],ge2int[3,1],ge2int[3,2],ge2int[3,3],ge2int[4,1],ge2int[4,2],ge2int[4,3],a*b^2*c,0,p);
else "error: too many generators";
end if;

if #ge3int eq 1 then
"error: not enough generators";
elif #ge3int eq 2 then
list3:=listmodp2(ge3int[1,1],ge3int[1,2],ge3int[1,3],ge3int[2,1],ge3int[2,2],ge3int[2,3],a^2*b*c,0,p);
elif #ge3int eq 3 then
list3:=listmodp3(ge3int[1,1],ge3int[1,2],ge3int[1,3],ge3int[2,1],ge3int[2,2],ge3int[2,3],ge3int[3,1],ge3int[3,2],ge3int[3,3],a^2*b*c,0,p);
elif #ge3int eq 4 then
list3:=listmodp4(ge3int[1,1],ge3int[1,2],ge3int[1,3],ge3int[2,1],ge3int[2,2],ge3int[2,3],ge3int[3,1],ge3int[3,2],ge3int[3,3],ge3int[4,1],ge3int[4,2],ge3int[4,3],a^2*b*c,0,p);
else "error: too many generators";
end if;

if #combinedmodp2a(p,a,b,c,list1,list2,list3) ne 1 then
continue;
else
solve:=true;
print "abc are",[a,b,c];
print "excluded at p=",p;
break pc;
end if;


end for;



return solve;


end function;

