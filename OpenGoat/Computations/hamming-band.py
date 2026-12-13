"""Exact two-step certificates for alternating Hamming bands.

Run with Python 3.10+ and no dependencies. The default grid has 200
parameter triples. --example prints the full 10-bit obstruction.
--csv prints the certificates and depth comparisons for all 200.
No floating point calculations are used.
"""
from fractions import Fraction
from math import lcm
from itertools import product
from collections import Counter
import sys


class Band:
    def __init__(self, a, d, k):
        self.a, self.d, self.k = a, d, k
        self.n = n = 2*a+d+k
        self.layers = range(d+1)
        self.base = max((a+i+1)*(n-a-i) for i in range(d))
        self.low, self.diag, self.high = [], [], []
        for i in self.layers:
            r = a+i
            self.low.append(r*(r-1) if i >= 2 else 0)
            self.high.append((n-r)*(n-r-1) if i+2 <= d else 0)
            self.diag.append((r*(n-r+1) if i else 0) +
                             ((n-r)*(r+1) if i < d else 0))

    def step(self, w):
        a, n, d = self.a, self.n, self.d
        return [(0 if i == 0 else (a+i)*w[i-1]) +
                (0 if i == d else (n-a-i)*w[i+1]) for i in self.layers]

    def check(self, w, c, lower):
        assert len(w) == self.d+1 and min(w) > 0
        y = self.step(self.step(w))
        if lower:
            assert all(y[i] > c*w[i] for i in self.layers)
        else:
            assert all(y[i] <= c*w[i] for i in self.layers)

    def upper(self, c):
        """Try to build a positive integer u with A^2 u <= c u."""
        w = [Fraction(1) for i in self.layers]
        for i in self.layers:
            t = (c-self.diag[i])*w[i] - self.low[i]*w[i-2]
            if self.high[i]:
                if t <= 0:
                    return None
                w[i+2] = t/self.high[i]
            elif t < 0:
                return None
        scale = lcm(*(x.denominator for x in w))
        u = [int(x*scale) for x in w]
        self.check(u, c, False)
        return u

    def lower(self, c, cap):
        """Greatest solution in [1,cap] or None if there is none.

        Each coordinate stays an upper bound on the same coordinate
        of *every* feasible integer solution. Updates preserve that
        invariant by nonnegativity of the two off-diagonal entries.
        A strict decrease lowers the integer sum, so this terminates.
        """
        w = [cap for i in self.layers]
        while True:
            changed = False
            for i in self.layers:
                t = self.low[i]*w[i-2] + (self.high[i]*w[i+2] if i+2 <= self.d else 0)
                den = c-self.diag[i]
                if den < 0:
                    continue
                if t <= den:
                    return None
                if den and (t-1)//den < w[i]:
                    w[i] = (t-1)//den
                    changed = True
            if not changed:
                self.check(w, c, True)
                return w

    def solve(self):
        tiny = [1 if i in (0,self.d) else 2 for i in self.layers]
        if self.d == 3:
            tiny = [1,3,1,1]
        self.check(tiny, 2*self.base, True)
        assert all((self.n+1)**2*x < 2*y for x,y in
                   zip(tiny, self.step(self.step(tiny))))
        # Search is just a way to find the two witnesses. Their checks
        # on adjacent thresholds prove optimality without a rounding test.
        lo, hi = 2*self.base, self.n**2
        while hi-lo > 1:
            mid = (lo+hi)//2
            if self.upper(mid) is None:
                lo = mid
            else:
                hi = mid
        upper = self.upper(hi)
        assert upper is not None
        cap = 1
        while self.lower(hi-1, cap) is None:
            cap *= 2
            if cap > 65536:
                raise ArithmeticError("increase witness search range")
        left = 0
        while cap-left > 1:
            mid = (cap+left)//2
            if self.lower(hi-1, mid) is None:
                left = mid
            else:
                cap = mid
        w = self.lower(hi-1, cap)
        assert max(w) == cap
        assert cap == 1 or self.lower(hi-1, cap-1) is None
        if cap > 255:
            assert self.lower(hi-1, 255) is None
            assert self.lower(hi-2, 255) is not None
        return hi, w, upper


def depth(bound):
    return (bound-1).bit_length()


def main():
    if '--example' in sys.argv:
        b = Band(1,6,2)
        r, w, u = b.solve()
        assert (r,max(w)) == (96,2351)
        print("One boundary",b.base,"best rounded bound",r)
        print("Smallest possible maximum weight",max(w))
        print("Witness",w,"upper witness",u)
        print("Positive slack",[y-(r-1)*x for x,y in zip(w,b.step(b.step(w)))])
        print("Witness at threshold 94 with cap 11", b.lower(94,11))
        return
    bad, depths = [], Counter()
    csv = '--csv' in sys.argv
    if csv:
        print("a,d,k,n,base,rounded,depth_gain,min_cap,witness,upper")
    for a,d,k in product(range(1,9),range(3,8),range(5)):
        b = Band(a,d,k)
        r,w,u = b.solve()
        gain = depth(r)-depth(b.base)
        depths[gain] += 1
        if max(w)>255:
            bad.append((a,d,k,r,max(w)))
        if csv:
            print(a,d,k,b.n,b.base,r,gain,max(w),' '.join(map(str,w)),
                  ' '.join(map(str,u)),sep=',')
    if not csv:
        print("Grid size",sum(depths.values()),"depth gains",dict(depths))
        print("Cases needing a cap above 255 for the optimal strict certificate")
        print("(left, span, skew, rounded bound, least cap)")
        for row in bad:
            print(row)


if __name__ == '__main__':
    main()
