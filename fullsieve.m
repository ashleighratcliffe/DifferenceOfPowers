function SafeGCD3(a,b,c)
    Z := Integers();

    // Force rationals → integers by clearing denominators
    na := Z!Numerator(a);
    da := Z!Denominator(a);

    nb := Z!Numerator(b);
    db := Z!Denominator(b);

    nc := Z!Numerator(c);
    dc := Z!Denominator(c);

    // Combine all integer parts
    return GCD(
        GCD(Abs(na),Abs(nb)),
        GCD(Abs(nc),GCD(da,GCD(db,dc)))
    );
end function;


// ================= mult =================
function mult(x1,y1,z1,x2,y2,z2,a)
Z := Integers();
   a   := Z!a;
 x1   := Z!x1;
    y1   := Z!y1;
    z1   := Z!z1;
x2 := Z!x2; y2 := Z!y2; z2 := Z!z2;

    if x1 eq 0 and z1 eq 0 then
        return [x2,y2,z2];
    elif x2 eq 0 and z2 eq 0 then
        return [x1,y1,z1];
    elif x2*z1 eq x1*z2 then
        if y2*z1 ne y1*z2 or y1 eq 0 then
            return [0,1,0];
        else
            x3 := Z!(2*y1*z1*(-8*x1*y1^2*z1 + (3*x1^2 + a*z1^2)^2));
y3 := Z!(-8*y1^4*z1^2 + (3*x1^2 + a*z1^2)*(12*x1*y1^2*z1 - (3*x1^2 + a*z1^2)^2));
z3 := Z!(8*y1^3*z1^3);

g := SafeGCD3(x3,y3,z3);


            if g gt 0 then
                return [x3 div g, y3 div g, z3 div g];
            else
                return [0,0,0];
            end if;
        end if;
    else
        x3 := Z!((x2*z1-x1*z2)*((y2*z1-y1*z2)^2*z1*z2 - (x2*z1-x1*z2)^2*(x2*z1+x1*z2)));
y3 := Z!((y2*z1-y1*z2)*((x2*z1-x1*z2)^2*(x2*z1+2*x1*z2) - (y2*z1-y1*z2)^2*z1*z2)
          - (x2*z1-x1*z2)^3*y1*z2);
z3 := Z!((x2*z1-x1*z2)^3*z1*z2);

g := SafeGCD3(x3,y3,z3);


        if g gt 0 then
            return [x3 div g, y3 div g, z3 div g];
        else
            return [0,0,0];
        end if;
    end if;
end function;

// ================= canonicalmodp =================
function canonicalmodp(x3,y3,z3,p)
    Z := Integers();

    // HARD coercion
    x3 := Z!x3; 
    y3 := Z!y3; 
    z3 := Z!z3;
    p  := Z!p;

    // ZERO short-circuit
    if x3 eq 0 and y3 eq 0 then
        if z3 eq 0 then
            return [0,0,0];
        else
            return [0,0,1];
        end if;
    end if;

g := SafeGCD3(x3,y3,z3);
gx := Z!x3; 
gy := Z!y3; 
gz := Z!z3;



    if g ne 0 then
        gx := gx div g;
        gy := gy div g;
        gz := gz div g;
    end if;

    gx := gx mod p;
    gy := gy mod p;
    gz := gz mod p;

    if gz ne 0 then
        U := InverseMod(gz,p);
        return [ (gx*U) mod p, (gy*U) mod p, 1 ];
    elif gy ne 0 then
        U := InverseMod(gy,p);
        return [ (gx*U) mod p, 1, 0 ];
    elif gx ne 0 then
        return [1,0,0];
    else
        return [0,0,0];
    end if;
end function;


// ================= powermodp =================
function powermodp(x0,y0,z0,a,p,d)
    xp0,yp0,zp0 := Explode(canonicalmodp(x0,y0,z0,p));
    if d eq 0 then
        return [0,1,0];
    elif d eq 1 then
        return [xp0,yp0,zp0];
    else
        xp,yp,zp := xp0,yp0,zp0;
        for ct in [2..d] do
            xn := mult(xp0,yp0,zp0,xp,yp,zp,a);
            xp,yp,zp := Explode(canonicalmodp(xn[1],xn[2],xn[3],p));
        end for;
        return [xp,yp,zp];
    end if;
end function;

// ================= maxpowermodp =================
function maxpowermodp(x0,y0,z0,a,p)
    xp0,yp0,zp0 := Explode(canonicalmodp(x0,y0,z0,p));
    xp,yp,zp := xp0,yp0,zp0;
    MM := 1000;
    for ct in [1..MM] do
        if xp eq 0 and zp eq 0 then
            return ct;
        else
            xn := mult(xp0,yp0,zp0,xp,yp,zp,a);
            xp,yp,zp := Explode(canonicalmodp(xn[1],xn[2],xn[3],p));
        end if;
    end for;
    return 1000;
end function;

// ================= listmodp for 1 generator =================
function listmodp1(bx1,by1,bz1,a,b,p)
Z := Integers();
   a   := Z!a;
    b   := Z!b;
    p   := Z!p;
bx1 := Z!bx1; by1 := Z!by1; bz1 := Z!bz1;
    rlist := [];
    pow1 := maxpowermodp(bx1,by1,bz1,a,p);
    for c1 in [0..pow1-1] do
        aux1 := powermodp(bx1,by1,bz1,a,p,c1);
        canonp := canonicalmodp(aux1[1],aux1[2],aux1[3],p);
        if not canonp in rlist then
            Append(~rlist,canonp);
        end if;
    end for;
    return rlist;
end function;

// ================= listmodp for 2 generators =================
function listmodp2(bx1,by1,bz1,bx2,by2,bz2,a,b,p)
Z := Integers();
   a   := Z!a;
    b   := Z!b;
    p   := Z!p;
bx1 := Z!bx1; by1 := Z!by1; bz1 := Z!bz1;
    bx2 := Z!bx2; by2 := Z!by2; bz2 := Z!bz2;

    rlist := [];
    pow1 := maxpowermodp(bx1,by1,bz1,a,p);
    pow2 := maxpowermodp(bx2,by2,bz2,a,p);
    for c1 in [0..pow1-1] do
        aux1 := powermodp(bx1,by1,bz1,a,p,c1);
        for c2 in [0..pow2-1] do
            aux2 := powermodp(bx2,by2,bz2,a,p,c2);
            prod := mult(aux1[1],aux1[2],aux1[3],aux2[1],aux2[2],aux2[3],a);
            canonp := canonicalmodp(prod[1],prod[2],prod[3],p);
            if not canonp in rlist then
                Append(~rlist,canonp);
            end if;
        end for;
    end for;
    return rlist;
end function;

// ================= listmodp for 3 generators =================
function listmodp3(bx1,by1,bz1,bx2,by2,bz2,bx3,by3,bz3,a,b,p)
Z := Integers();
   a   := Z!a;
    b   := Z!b;
    p   := Z!p;
bx1 := Z!bx1; by1 := Z!by1; bz1 := Z!bz1;
    bx2 := Z!bx2; by2 := Z!by2; bz2 := Z!bz2;
 bx3 := Z!bx3; by3 := Z!by3; bz3 := Z!bz3;
    rlist := [];
    pow1 := maxpowermodp(bx1,by1,bz1,a,p);
    pow2 := maxpowermodp(bx2,by2,bz2,a,p);
    pow3 := maxpowermodp(bx3,by3,bz3,a,p);

    for c1 in [0..pow1-1] do
        aux1 := powermodp(bx1,by1,bz1,a,p,c1);
        for c2 in [0..pow2-1] do
            aux2 := powermodp(bx2,by2,bz2,a,p,c2);
            prod12 := mult(aux1[1],aux1[2],aux1[3],aux2[1],aux2[2],aux2[3],a);
            prod12 := canonicalmodp(prod12[1],prod12[2],prod12[3],p);
            for c3 in [0..pow3-1] do
                aux3 := powermodp(bx3,by3,bz3,a,p,c3);
                prod123 := mult(prod12[1],prod12[2],prod12[3],aux3[1],aux3[2],aux3[3],a);
                canonp := canonicalmodp(prod123[1],prod123[2],prod123[3],p);
                if not canonp in rlist then
                    Append(~rlist,canonp);
                end if;
            end for;
        end for;
    end for;
    return rlist;
end function;

// ================= listmodp for 4 generators =================
function listmodp4(bx1,by1,bz1,bx2,by2,bz2,bx3,by3,bz3,bx4,by4,bz4,a,b,p)

Z := Integers();
 bx1 := Z!bx1; by1 := Z!by1; bz1 := Z!bz1;
    bx2 := Z!bx2; by2 := Z!by2; bz2 := Z!bz2;
 bx3 := Z!bx3; by3 := Z!by3; bz3 := Z!bz3;
    bx4 := Z!bx4; by4 := Z!by4; bz4 := Z!bz4;
    a   := Z!a;
    b   := Z!b;
    p   := Z!p;


    rlist := [];
    pow1 := maxpowermodp(bx1,by1,bz1,a,p);
    pow2 := maxpowermodp(bx2,by2,bz2,a,p);
    pow3 := maxpowermodp(bx3,by3,bz3,a,p);
    pow4 := maxpowermodp(bx4,by4,bz4,a,p);

    for c1 in [0..pow1-1] do
        aux1 := powermodp(bx1,by1,bz1,a,p,c1);
        for c2 in [0..pow2-1] do
            aux2 := powermodp(bx2,by2,bz2,a,p,c2);
            prod12 := mult(aux1[1],aux1[2],aux1[3],aux2[1],aux2[2],aux2[3],a);
            prod12 := canonicalmodp(prod12[1],prod12[2],prod12[3],p);
            for c3 in [0..pow3-1] do
                aux3 := powermodp(bx3,by3,bz3,a,p,c3);
                prod123 := mult(prod12[1],prod12[2],prod12[3],aux3[1],aux3[2],aux3[3],a);
                prod123 := canonicalmodp(prod123[1],prod123[2],prod123[3],p);
                for c4 in [0..pow4-1] do
                    aux4 := powermodp(bx4,by4,bz4,a,p,c4);
                    prod1234 := mult(prod123[1],prod123[2],prod123[3],aux4[1],aux4[2],aux4[3],a);
                    canonp := canonicalmodp(prod1234[1],prod1234[2],prod1234[3],p);
                    if not canonp in rlist then
                        Append(~rlist,canonp);
                    end if;
                end for;
            end for;
        end for;
    end for;
    return rlist;
end function;


// ================= combinedmodp2 =================
function combinedmodp2(p, aval, bval, cval, list1, list2, list3)
    reslist := [];

    for x in [0..p-1] do
        for y in [0..p-1] do
            for z in [0..p-1] do

                // Projective normalisation (EXACT Mathematica logic)
                if not ( z eq 1 or
                         (y eq 1 and z eq 0) or
                         (x eq 1 and y eq 0 and z eq 0) ) then
                    continue;
                end if;

                if (aval*x^8 + bval*y^8 + cval*x^4*z^4) mod p ne 0 then
                    continue;
                end if;

                canonp1 := canonicalmodp(
                    (-bval*cval*x^2*y^4),
                    (bval*cval^2*y^2*x^2*z^2),
                    (x^6),
                    p
                );

                canonp2 := canonicalmodp(
                    (-aval*bval*z*x^5),
                    (aval*bval^2*x^2*y^4),
                    (x^3*z^3),
                    p
                );

                canonp3 := canonicalmodp(
                    (-cval*aval*y^2*x^2*z^2),
                    (cval*aval^2*z*x^5),
                    (y^6),
                    p
                );

                if canonp1 in list1 and canonp2 in list2 and canonp3 in list3 then
                    Append(~reslist, [x,y,z]);
                end if;

            end for;
        end for;
    end for;

    return reslist;
end function;


// ================= combinedmodp2a =================
function combinedmodp2a(p,aval,bval,cval,list1,list2,list3)

    F := GF(p);
    reslist := [];

    Append(~list1,[0,0,0]);
    Append(~list2,[0,0,0]);
    Append(~list3,[0,0,0]);

    for x in F do
        for y in F do
            for z in F do

                // equation over GF(p)
                if aval*x^8 + bval*y^8 + cval*z^4 ne 0 then
                    continue;
                end if;

                // CORRECT integer lifts
                xi := Integers()!Eltseq(x)[1];
                yi := Integers()!Eltseq(y)[1];
                zi := Integers()!Eltseq(z)[1];

                canonp1 := canonicalmodp(
                    -bval*cval*xi^2*yi^4,
                     bval*cval^2*yi^2*zi^2,
                     xi^6,
                     p
                );

                canonp2 := canonicalmodp(
                    -aval*bval*zi*xi^4,
                     aval*bval^2*xi^2*yi^4,
                     zi^3,
                     p
                );

                canonp3 := canonicalmodp(
                    -cval*aval*yi^2*zi^2,
                     cval*aval^2*zi*xi^4,
                     yi^6,
                     p
                );

                if canonp1 in list1 and
                   canonp2 in list2 and
                   canonp3 in list3 then
                    Append(~reslist,[xi,yi,zi]);
                end if;

            end for;
        end for;
    end for;

    return reslist;
end function;

function combinedmodp2b(p,aval,bval,cval,lista,listb)

    F := GF(p);
    reslist := [];

    Append(~lista,[0,0,0]);
    Append(~listb,[0,0,0]);
   

    for x in F do
        for y in F do
            for z in F do

                // equation over GF(p)
                if aval*x^8 + bval*y^8 + cval*z^4 ne 0 then
                    continue;
                end if;

                // CORRECT integer lifts
                xi := Integers()!Eltseq(x)[1];
                yi := Integers()!Eltseq(y)[1];
                zi := Integers()!Eltseq(z)[1];

                canonp1 := canonicalmodp(
                    -bval*cval*xi^2*yi^4,
                     bval*cval^2*yi^2*zi^2,
                     xi^6,
                     p
                );

                canonp3 := canonicalmodp(
                    -cval*aval*yi^2*zi^2,
                     cval*aval^2*zi*xi^4,
                     yi^6,
                     p
                );

              
                if canonp1 in lista and
                   canonp3 in listb then
                    Append(~reslist,[xi,yi,zi]);
                end if;

            end for;
        end for;
    end for;

    return reslist;
end function;

// ================= combinedmodp2c =================
function combinedmodp2c(p,aval,bval,cval,lista,listb)

    F := GF(p);
    reslist := [];

    Append(~lista,[0,0,0]);
    Append(~listb,[0,0,0]);

    for x in F do
        for y in F do
            for z in F do

                // equation over GF(p)
                if aval*x^8 + bval*y^8 + cval*z^4 ne 0 then
                    continue;
                end if;

                // CORRECT integer lifts
                xi := Integers()!Eltseq(x)[1];
                yi := Integers()!Eltseq(y)[1];
                zi := Integers()!Eltseq(z)[1];


                canonp2 := canonicalmodp(
                    -aval*bval*zi*xi^4,
                     aval*bval^2*xi^2*yi^4,
                     zi^3,
                     p
                );

                canonp3 := canonicalmodp(
                    -cval*aval*yi^2*zi^2,
                     cval*aval^2*zi*xi^4,
                     yi^6,
                     p
                );

                if  canonp2 in lista and
                   canonp3 in listb then
                    Append(~reslist,[xi,yi,zi]);
                end if;

            end for;
        end for;
    end for;

    return reslist;
end function;
