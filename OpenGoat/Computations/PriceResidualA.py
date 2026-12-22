"""Check the residual plane pricing certificates for OpenGoat 28708cfa136a.

Run with Python 3.10+ and assertions enabled, alongside RowEight.py
and PriceResidualA0.xz. No solver or external Python packages are used.
"""
from array import array
from hashlib import sha256
from pathlib import Path
import lzma
import sys

from RowEight import M as N, bits, clear, rectangles

R = [744974922,743892521,1035857787,406474848,1022868975,710265962,708030025,997718971,812193312,1005514479,934803198,931098109,922673115,35921952,937163631,796835710,788396797,803993083,0,801071023,519827390,535289725,534724347,69240864,528349135]
Z = [216085,4408341,4410388,16976917,16993285,20990997,21040149,21056532,21120021,21122053,21171217,21185553,21186565,21186577,21186580,5363744,5822528,5883936,5886016,5888000,2183764,2298452,4278484,21055572,98998,171600,3688612,20072608,6314576,3152529,3168897,5261969,5264017,6298257,6314513,6314640,7358609,7359120,7361153,7362577,7363200,151174,673444,674438,674980,675458,675488,181924,706208,236549,2300933,4379665,21152785,102036,197334,5806656,5359760]
CAP = 1_000_000
COUNT = len(Z)
CELLS = [(i,j) for i in range(25) for j in bits(R[i])]
WIDTH = len(CELLS)


def check():
    if not __debug__:
        raise RuntimeError("Enable assertions")
    assert len(R) == 25 and WIDTH == 474
    assert COUNT == len(set(Z)) == 57
    assert all(0 <= u < 2**30 and not u & v for u,v in zip(R,N))
    assert all(0 <= z < 2**25 for z in Z)
    planes = lzma.decompress(Path(__file__).with_name("PriceResidualA0.xz").read_bytes())
    size = COUNT * WIDTH
    assert len(planes) == 4 * size
    raw = bytearray(len(planes))
    for k in range(4):
        raw[k::4] = planes[k*size:(k+1)*size]
    assert sha256(raw).hexdigest() == "ab5604cc326d1d2fefca3bb934e5edf530891044c72ad06dd0f6b682d91cc3de"
    prices = array("I")
    assert prices.itemsize == 4
    prices.frombytes(raw)
    if sys.byteorder == "big":
        prices.byteswap()
    assert max(prices) * WIDTH < 1 << 31

    totals, removed = [], []
    for h,z in enumerate(Z):
        p = prices[h*WIDTH:(h+1)*WIDTH]
        c = clear(z)
        gone = [k for k,(i,j) in enumerate(CELLS) if z >> i & 1 and c >> j & 1]
        assert all(p[k] == 0 for k in gone)
        removed.append(len(gone))
        totals.append(sum(p))
        assert totals[-1] > 10 * CAP
    print("cases and removed cell counts:", COUNT, sorted(set(removed)))
    print("minimum and maximum demand:", min(totals), max(totals))

    # Each lane of a packed integer is the price for a single z.
    # No lane can overflow the low 31 bits, even for the full set E.
    lanes = ((1 << (32*COUNT)) - 1) // ((1 << 32) - 1)
    bias = lanes * ((1 << 31) - 1 - CAP)
    top = lanes << 31
    packed = [[0] * 30 for _ in range(25)]
    for k,(i,j) in enumerate(CELLS):
        packed[i][j] = sum(prices[h*WIDTH+k] << (32*h) for h in range(COUNT))
    checked = 0
    for u,c in rectangles():
        load = sum(packed[i][j] for i in bits(u) for j in bits(R[i] & c))
        assert ((load + bias) & top) == 0, u
        checked += 1
    assert checked == 360905
    print("eligible loads checked:", checked * COUNT)
    print("All eligible loads <= 1000000")


if __name__ == "__main__":
    check()
