load "fullsieve.m";
load "sieve.m";

abccurves := function(a,b,c)
E1:=EllipticCurve([0,0,0,a*b*c^2,0]);
E2:=EllipticCurve([0,0,0,a*b^2*c,0]);
E3:=EllipticCurve([0,0,0,a^2*b*c,0]);
if Rank(E1)gt 0 and Rank(E2)gt 0 and Rank(E3)gt 0 then
return true; 
else return false;
end if;
end function;






Diff4powers := function(k, m)
    polylist := [];
print [k,m];
P2<x,y,z> := ProjectiveSpace(Rationals(),2);
C := Curve(P2,k*x^4-k*y^4-m*z^4);
pts:=RationalPoints(C : Bound := 10000);
if #pts gt 2 then
return pts;

else

n:=m*k^3;
nfac:=Factorisation(n);
for i in nfac do
if i[2] ge 4 then
return "factor 4th power";
end if;
end for; 

E1:=EllipticCurve([0,0,0,n,0]);
E2:=EllipticCurve([0,0,0,-n,0]);
E3:=EllipticCurve([0,0,0,-n^2,0]);
if Rank(E1)eq 0 or Rank(E2)eq 0 or Rank(E3)eq 0 then
return "excluded at easy curves"; 
else 

    /* Exact replacement of Mathematica MinValue */
    N := 2*m*k^3;
    fac := Factorization(N);

    l4 := 1;
    for f in fac do
        p := f[1];
        e := f[2];
        l4 *:= p^(4 * (e div 4));
    end for;

    n1 := N div l4;

    /* Find all (a,b,c) with abc = n1, gcd conditions, a >= b */
    abcres := [];
    for a in Divisors(n1) do
        for b in Divisors(n1 div a) do
            if n1 mod (a*b) ne 0 then continue; end if;
            c := n1 div (a*b);
            if a gt 0 and b gt 0 and c gt 0 and
               GCD(a,b) eq 1 and GCD(a,c) eq 1 and GCD(b,c) eq 1 and
               a ge b then
                Append(~abcres, <a,b,c>);
            end if;
        end for;
    end for;
print abcres;

    /* Main loop over abc */
    for abc in abcres do
        ar := abc[1];
        br := abc[2];
        cr := abc[3];
	if IsSquare(cr) then
		_,rootc:=IsSquare(cr);
		if IsSquare(rootc) and (IsSquare(ar) or IsSquare(br)) then 
			solved:=true;
			print [ar,br,cr], "Exclude by Mordell's Theorem"; 
		end if;

	end if;


        prlist := [
            <2,1>, <2,2>, <2,3>, <2,4>, <2,5>, <2,6>,
            <3,1>, <3,2>, <3,3>, <3,4>,
            <5,1>, <5,2>,
            <7,1>, <7,2>
        ];

        if (ar*br*cr) mod 11 eq 0 then
            Append(~prlist, <11,1>);
            Append(~prlist, <11,2>);
        end if;
        if (ar*br*cr) mod 13 eq 0 then
            Append(~prlist, <13,1>);
            Append(~prlist, <13,2>);
        end if;
        if (ar*br*cr) mod 17 eq 0 then
            Append(~prlist, <17,1>);
            Append(~prlist, <17,2>);
        end if;
        if (ar*br*cr) mod 19 eq 0 then
            Append(~prlist, <19,1>);
            Append(~prlist, <19,2>);
        end if;
        if (ar*br*cr) mod 23 eq 0 then
            Append(~prlist, <23,1>);
        end if;
        if (ar*br*cr) mod 29 eq 0 then
            Append(~prlist, <29,1>);
        end if;
        if (ar*br*cr) mod 31 eq 0 then
            Append(~prlist, <31,1>);
        end if;

        R<u,v,w> := PolynomialRing(Integers(),3);
        poly := ar^2*u^8 + br^2*v^8 - cr*w^4;

        solved := false;

        for pr in prlist do
            if solved then break; end if;

            p := pr[1];
            r := pr[2];
            modulus := p^r;

            Zm := Integers(modulus);
            Rm<uM,vM,wM> := PolynomialRing(Zm,3);

            f := Zm!(ar^2)*uM^8 + Zm!(br^2)*vM^8 - Zm!(cr)*wM^4;

            sol := [];
            for uu in Zm do
                for vv in Zm do
                    for ww in Zm do
                        if Evaluate(f, [uu,vv,ww]) eq 0 then
                            Append(~sol, <uu,vv,ww>);
                        end if;
                    end for;
                end for;
            end for;

            resuv := false;
            resuw := false;
            resvw := false;

            for s in sol do
                ur := Integers()!s[1];
                vr := Integers()!s[2];
                wr := Integers()!s[3];

                if not (ur mod p eq 0 and vr mod p eq 0) then
                    resuv := true;
                end if;
                if not (ur mod p eq 0 and wr mod p eq 0) then
                    resuw := true;
                end if;
                if not (vr mod p eq 0 and wr mod p eq 0) then
                    resvw := true;
                end if;
            end for;

            if not resuv then
                /* print "poly =", poly, ": Analysis modulo", modulus,
                      "shows that both u and v must be divisible by", p; */
                solved := true;
            end if;
            if not resuw then
                /* print "poly =", poly, ": Analysis modulo", modulus,
                      "shows that both u and w must be divisible by", p; */
                solved := true;
            end if;
            if not resvw then
                /* print "poly =", poly, ": Analysis modulo", modulus,
                      "shows that both v and w must be divisible by", p; */
                solved := true;
            end if;

        end for;

        if not solved then
             print "poly =", poly, ": No local obstructions found."; 
            if abccurves(ar^2,br^2,-cr) then  
		if Sieve(ar^2,br^2,-cr) eq false then       
		Append(~polylist, poly);
		end if;
        end if;
	end if;
    end for;

    return polylist;
end if;

end if;

end function;
