"""Remaining height-eight-or-more cases of the 474-cell plane.

First run PriceResidualQS.py for the original fourteen cases.
Then run python -B PriceResidualQW.py with assertions enabled.
"""
from pathlib import Path
from hashlib import sha256
from struct import iter_unpack
import lzma
from PriceResidualQS import CAP, BOUND, SETS, MASK, CELLS, INDEX
from RowEight import rectangles, bits, clear


def data():
    raw = bytearray()
    for i in range(3):
        f = Path(__file__).with_name(f'PriceResidualQW{i}.xz')
        q = lzma.decompress(f.read_bytes())
        assert len(q) % (4*601) == 0
        n = len(q)//4
        part = bytearray(len(q))
        for k in range(4):
            part[k::4] = q[k*n:(k+1)*n]
        raw.extend(part)
    assert len(raw) == 3123*4*601
    assert sha256(raw).hexdigest() == "c9e5ec2333adc29282e8b8c1460c5080701a8d687a8acfddac5cec4908db0938"
    return raw


def verify():
    if not __debug__:
        raise RuntimeError("Enable assertions")
    raw = data()
    E = {(i,j) for i,m in enumerate(MASK) for j in bits(m)}
    assert len(E) == 474
    rects = list(rectangles())
    assert len(rects) == 360905
    choices = {u for u,c in rects if u.bit_count() >= 8 and
               sum((MASK[i]&c).bit_count() for i in bits(u)) >= 44}
    assert len(choices) == 3137 and len(SETS) == len(set(SETS)) == 14
    assert set(SETS) <= choices
    need = sorted(choices - set(SETS))
    assert len(need) == 3123
    costs = []
    bounded = 0
    for i,(z,*p) in enumerate(iter_unpack("<601I",raw)):
        assert z == need[i] and max(p)*600 < 1<<31
        if max(p) <= BOUND:
            bounded += 1
        D = E - {(x,y) for x in bits(z) for y in bits(clear(z))}
        total = sum(p[INDEX[x]] for x in D)
        assert total == sum(p) and total > 10 * CAP
        costs.append(total)
    print("minimum and maximum demand:", min(costs),max(costs))
    print("Total number of capped cases:", bounded + len(SETS))
    one = ((1 << (32*len(need)))-1)//((1<<32)-1)
    high = one << 31
    bias = one * ((1<<31)-1-CAP)
    packed = []
    for j in range(1,601):
        v = bytearray(4*len(need))
        for k in range(4):
            v[k::4] = raw[4*j+k::4*601]
        packed.append(int.from_bytes(v,"little"))
    for u,c in rects:
        load = sum(packed[INDEX[i,j]] for i in bits(u) for j in bits(c))
        assert not (load+bias)&high, u
    print("eligible loads checked:", len(need)*len(rects))
    print("All eligible loads <=", CAP)


if __name__ == "__main__":
    verify()
