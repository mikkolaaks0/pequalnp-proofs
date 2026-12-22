"""Direct prices for both sizes of pinned fourth block in the plane.

Run python -B PricePinnedFP.py with assertions enabled in this folder.
Requires RowEight.py and the companion XZ data.
"""
from pathlib import Path
from hashlib import sha256
from struct import iter_unpack
import lzma
from RowEight import M, LINES, code, rectangles, bits, clear

CAP = 1_000_000
BOUND = 200_000
CELLS = [(i,j) for i in range(25) for j in bits(LINES ^ M[i])]
INDEX = dict(zip(CELLS, range(600)))


def data():
    raw = bytearray()
    for i in range(5):
        f = Path(__file__).with_name(f'PricePinnedFP{i}.xz')
        q = lzma.decompress(f.read_bytes())
        assert len(q) % (4*601) == 0
        n = len(q)//4
        part = bytearray(len(q))
        for k in range(4):
            part[k::4] = q[k*n:(k+1)*n]
        raw.extend(part)
    assert len(raw) == 5436*4*601
    assert sha256(raw).hexdigest() == "b2218823ef7c20dca7dc2b86bd045dfab91ebea4d763916f0b6521074e8d2b23"
    return raw


def verify():
    if not __debug__:
        raise RuntimeError("Enable assertions")
    raw = data()
    assert len(INDEX) == 600
    a = code((0,1,5,6,13,23))
    assert clear(a) == code((2,4,7,8,12,19,23,24,28))
    E = set(CELLS)
    for r in (a,code((3,5,10,19)),code((5,9,15,16,21))):
        E.difference_update((i,j) for i in bits(r) for j in bits(clear(r)))
    assert len(E) == 458
    rects = [(u,c) for u,c in rectangles() if not (u >> 5) & 1]
    assert len(rects) == 262930
    need = sorted(u for u,c in rects if (u & 5) == 5 and c >> 18 & 1)
    assert len(need) == len(set(need)) == 5436
    small = sum(u.bit_count() <= 6 for u in need)
    assert small == 2303 and len(need)-small == 3133
    print("Height at most six and height above six:", small,len(need)-small)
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
    assert bounded == len(need)
    print("Fin 200001 witnesses:", bounded)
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
