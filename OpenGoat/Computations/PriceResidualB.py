"""Check the residual plane pricing certificates for OpenGoat bdf50eda505d.

Run with Python 3.10+ and assertions enabled, alongside RowEight.py
and PriceResidualB0.xz. No solver or external Python packages are used.
"""
from array import array
from hashlib import sha256
from pathlib import Path
import lzma
import sys

from RowEight import M as N, bits, clear, rectangles

R = [744974922,743892521,1035857787,406474848,1022868975,710265962,708030025,997718971,812193312,1005514479,934803198,931098109,922673115,35921952,937163631,796835710,788396797,803993083,0,801071023,519827390,535289725,534724347,69240864,528349135]
Z = [99990,115862,116358,181894,181906,181908,213654,214550,214662,230038,231060,246418,246806,246930,247316,153140,202324,214580,214612,217684,218660,693393,709649,5424768,5817984,2136721,1262614,3167936,22140928,695872,1711680,1743424,2268736,2788928,3315264,3316800,3706432,3708480,3709504,3806784,3808768,3837440,3840064,3841024,6390321,6392368,6330928,6396448,183938,184000,1248389,3345540,5820421,5820929,16944708,17912838,20585472]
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
    planes = lzma.decompress(Path(__file__).with_name("PriceResidualB0.xz").read_bytes())
    size = COUNT * WIDTH
    assert len(planes) == 4 * size
    raw = bytearray(len(planes))
    for k in range(4):
        raw[k::4] = planes[k*size:(k+1)*size]
    assert sha256(raw).hexdigest() == "b0b896a7c42de42a201af7e3f730f2e6e4c0f8a39e64ca8b7ac0522e6b36defb"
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
