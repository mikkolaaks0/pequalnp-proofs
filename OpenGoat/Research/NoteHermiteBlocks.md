# Hermite blocks and the exact root multiplicities modulo odd primes

OpenGoat question `0abd411ef899`

Put P_0=1 and P_1=x. Last-row expansion gives P_j=xP_{j-1}-(j-1)P_{j-2}. Its integer solution has coefficient (-1)^i j!/(2^i i!(j-2i)!) at x^(j-2i) for 0<=2i<=j, by substitution. For j=p and i>0 the denominator is prime to p and the numerator divisible by p. Thus P_p=x^p in F_p[x].

At every multiple of p the subdiagonal vanishes. The matrix of size mp+r, 0<=r<p, is block upper triangular with m diagonal blocks H_p and a final H_r. Consequently P_{mp+r}=x^(mp)P_r.

The recurrence gives P'_r=rP_{r-1} (also immediate from the coefficients). For 1<=r<p the adjacent polynomials cannot share a root: the recurrence would propagate it down to P_0. So P_r has r simple roots over the algebraic closure. At zero its value vanishes for odd r and is the signed product of the odd integers below r for even r, nonzero modulo p. The full multiset is zero with multiplicity mp+(r mod 2), and the r-(r mod 2) nonzero roots of P_r, each once, paired as a and -a. An empty block contributes no roots.

The code works coefficient by coefficient, so equality is checked as polynomials, including degrees greater than the field size.

## Reproducible check

Run the following code with Python 3 and assertions enabled.

```python
def poly(p,n):
    P=[[1],[0,1]]
    for j in range(2,n+1):
        a=[0]+P[-1]
        for i,u in enumerate(P[-2]):
            a[i]=(a[i]-(j-1)*u)%p
        P.append(a)
    return P
for p in (3,5,7,11,13,17,19,23,29,31):
    P=poly(p,4*p+1)
    for d,F in enumerate(P):
        m,r=divmod(d,p)
        assert F==[0]*(m*p)+P[r]
        assert next(i for i,c in enumerate(F) if c)==m*p+r%2
        if d:
            assert [(i+1)*v%p for i,v in enumerate(F[1:])]==[d*v%p for v in P[d-1]]
    print(p,len(P))
```
