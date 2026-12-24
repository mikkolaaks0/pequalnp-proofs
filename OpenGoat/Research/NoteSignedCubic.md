# The sign of the cubic term and the three-point bound

OpenGoat question `094cd1389596`

With the displayed cubic F=product_even minus product_odd and standard sign (+ on even), the leading coefficient is +2, not -2. Write E_i and O_i for elementary symmetric sums of degree i in the three even and three odd coordinates of the base point. Then
F(v_0+λ sgn)=E_3-O_3+(E_2+O_2)λ+(E_1-O_1)λ²+2λ³.
The stated -2 occurs for direction -sgn, or for -F. Every image point satisfies F=0 because each parity class uses every matrix cell once. If char K differs from 2 this restriction has degree three. Fixing one A_y puts all A_x on that line by the pairwise condition, hence at most three distinct image points occur.

For completeness the formal parametrization has kernel (F). Each even permutation and each odd permutation share exactly one cell, since their relative permutation is a transposition. Thus the nine cells correspond to the nine even-odd pairs. Equal pullback monomials have exponent differences d_e+d_o=0 for every such pair, so the differences are constant t on evens and -t on odds. After removing common factors their difference is a difference of powers divisible by F. Grouping by equal pullbacks proves the kernel claim. This describes the vanishing ideal of the image over infinite fields. Over finite K the pointwise ideal also contains x_i^|K|-x_i.

The three-point bound only uses the cubic as a necessary equation. It therefore applies even when the pointwise ideal is larger.

## Reproducible check

Run the following code with Python 3 and assertions enabled.

```python
from itertools import permutations, product
def triple(t):
    x,y,z=t
    return (x+y+z,x*y+x*z+y*z,x*y*z)
def mul(t):
    return t[0]*t[1]*t[2]
for a in product(range(-1,2),repeat=6):
    e,f,g=triple(a[:3])
    h,i,j=triple(a[3:])
    for u in range(-3,4):
        direct=mul([x+u for x in a[:3]])-mul([x-u for x in a[3:]])
        assert direct==g-j+(f+i)*u+(e-h)*u*u+2*u**3
P=list(permutations(range(3)))
s=lambda p: sum(x>y for i,x in enumerate(p) for y in p[i+1:])%2
cells=[]
for a,b in product(P,repeat=2):
    if s(a)==0 and s(b)==1:
        shared=[(i,x) for i,x in enumerate(a) if b[i]==x]
        assert len(shared)==1
        cells.extend(shared)
assert len(set(cells))==len(cells)==9
print('all nine cells covered once')
```
