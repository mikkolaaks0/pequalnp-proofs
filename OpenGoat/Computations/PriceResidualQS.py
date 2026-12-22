"""Fourteen direct witnesses for OpenGoat 82f1209e4590.

Run python -B PriceResidualQS.py with assertions enabled.
Requires RowEight.py and PriceResidualQS0.xz in this folder.
"""
from pathlib import Path
from hashlib import sha256
from struct import iter_unpack
import lzma
from RowEight import M as N, LINES, bits, clear, rectangles

MASK = [744974922,743892521,1035857787,406474848,1022868975,710265962,708030025,997718971,812193312,1005514479,934803198,931098109,922673115,35921952,937163631,796835710,788396797,803993083,0,801071023,519827390,535289725,534724347,69240864,528349135]
SETS = [22140928,695872,1711680,1743424,2268736,2788928,3315264,3316800,3706432,3708480,3709504,3806784,3808768,3837440]
CELLS = [(i,j) for i in range(25) for j in bits(LINES ^ N[i])]
INDEX = dict(zip(CELLS, range(600)))
CAP = 1_000_000
BOUND = 40_000


def run():
    if not __debug__:
        raise RuntimeError("Enable assertions")
    assert N == [34636833,35719234,37884036,42213640,50872848,69345793,71581730,76022852,83921032,68227344,138938625,142643714,151068708,135413832,136578192,276906113,285345026,269748740,271061032,272670800,553914433,538452098,539017476,541132296,545392688]
    assert len(INDEX) == 600 and len(MASK) == 25
    assert all(0 <= m <= LINES and not m & n for m,n in zip(MASK,N))
    assert len(set(SETS)) == len(SETS) == 14 and 25 * BOUND == CAP
    raw = lzma.decompress(Path(__file__).with_name("PriceResidualQS0.xz").read_bytes())
    assert sha256(raw).hexdigest() == "681e5272c4b91312f0021fce91fe38ef60ee86d72741663a2e7ff845bdae7aa9"
    assert len(raw) == 2 * len(SETS) * len(CELLS)
    values = list(iter_unpack("<600H",raw))
    E = {(i,j) for i,m in enumerate(MASK) for j in bits(m)}
    assert len(E) == 474
    totals = []
    for z,p in zip(SETS,values):
        s = z & ((1 << 25)-1)
        c = clear(s)
        missing = E - {(i,j) for i in bits(s) for j in bits(c)}
        total = sum(p[INDEX[x]] for x in missing)
        assert max(p) <= BOUND and total == sum(p) and total > 10 * CAP
        totals.append(total)
        print(z, len(missing), total, max(p))
    print("minimum and maximum demand:", min(totals), max(totals))
    # Every full rectangle is tested, even at previously removed cells.
    # Columns outside E and previously removed cells cost zero.
    packed = [sum(v << (32*i) for i,v in enumerate(row)) for row in zip(*values)]
    assert 600 * BOUND < (1<<31)
    one = sum(1 << (32*i) for i in range(len(values)))
    high = one << 31
    bias = one * ((1<<31)-1-CAP)
    count = 0
    for u,c in rectangles():
        load = sum(packed[INDEX[i,j]] for i in bits(u) for j in bits(c))
        assert not (load + bias) & high
        count += 1
    assert count == 360905
    print("eligible loads checked:", len(SETS)*count)
    print("All eligible loads <=", CAP)


if __name__ == "__main__":
    run()
