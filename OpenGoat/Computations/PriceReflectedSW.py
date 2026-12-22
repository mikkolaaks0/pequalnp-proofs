"""Integer witnesses for every fourth block of weight at least 268.

Run python -B PriceReflectedSW.py with assertions enabled in this folder.
Requires RowEight.py and the companion XZ data.
"""
from pathlib import Path
from hashlib import sha256
from struct import iter_unpack
import lzma
from RowEight import M, LINES, code, rectangles, bits, clear

CAP = 1_000_000
BOUND = 1_000_000
CELLS = [(i,j) for i in range(25) for j in bits(LINES ^ M[i])]
INDEX = dict(zip(CELLS, range(600)))


RX = [1,0,4,3,2,21,20,24,23,22,16,15,19,18,17,11,10,14,13,12,6,5,9,8,7,25,26,27,28,29]
RY = [0,1,2,3,4,21,22,23,24,20,17,18,19,15,16,13,14,10,11,12,9,5,6,7,8,26,25,29,28,27]
ROW = [0,0,1,2,1,0,0,1,2,1,3,3,4,5,4,6,6,7,8,7,3,3,4,5,4]
TABLE = [[0,6,0,0,0,0,7,0,0,6,0,14,0,12,8,0,7,7,13,0,0,3,5,0,0,0,10,12,0,12],[7,6,0,0,7,5,4,0,6,6,7,5,0,5,5,4,8,0,4,4,6,6,0,7,8,0,7,3,4,5],[0,0,0,0,0,12,5,0,0,0,0,0,11,0,5,0,0,5,0,11,5,12,0,0,0,0,0,5,14,0],[0,7,10,0,8,0,7,8,0,5,5,0,8,3,9,6,6,7,6,0,7,1,0,8,9,4,3,0,5,5],[8,7,0,0,10,0,3,9,9,7,5,7,4,0,4,8,0,2,5,6,4,5,7,10,0,6,5,0,5,5],[0,0,0,0,0,14,0,0,0,0,0,0,0,13,0,0,0,0,13,0,0,14,0,0,0,10,0,0,0,0],[0,10,5,2,10,3,6,0,3,7,8,3,4,4,0,4,0,8,3,4,7,3,6,0,3,7,7,5,0,5],[6,8,0,0,11,1,6,8,8,0,6,0,7,4,6,4,6,6,0,7,0,1,6,8,8,3,3,6,0,6],[]]

def weight(i,j):
    x = RX[j] if i % 5 in (1,4) else j
    y = RY[x] if i // 5 in (1,4) else x
    t = TABLE[ROW[i]]
    return t[y] if t else 0

def data():
    raw = bytearray()
    for i in range(3):
        f = Path(__file__).with_name(f'PriceReflectedSW{i}.xz')
        q = lzma.decompress(f.read_bytes())
        assert len(q) % (4*601) == 0
        n = len(q)//4
        part = bytearray(len(q))
        for k in range(4):
            part[k::4] = q[k*n:(k+1)*n]
        raw.extend(part)
    assert len(raw) == 2640*4*601
    assert sha256(raw).hexdigest() == "975ddad590a5a253304f4bdb50f69a5e5b3fdcbfa61cce9c76c4b0eb1f99817c"
    return raw


def verify():
    if not __debug__:
        raise RuntimeError("Enable assertions")
    raw = data()
    assert len(INDEX) == 600
    a = code((0,1,5,6,13,23))
    assert clear(a) == code((2,4,7,8,12,19,23,24,28))
    E = set(CELLS)
    for r in (a,code((3,13,18)),code((8,18,23))):
        E.difference_update((i,j) for i in bits(r) for j in bits(clear(r)))
    assert len(E) == 474
    rects = [(u,c) for u,c in rectangles() if not (u >> 18) & 1]
    assert len(rects) == 262930
    for i in range(25):
        for j in range(30):
            if (i,j) not in E:
                assert weight(i,j) == 0
    assert sum(weight(i,j) for i,j in E) == 2938
    assert 267*11 < 2938 <= 268*11
    need = []
    highest = 0
    for u,c in rects:
        v = sum(weight(i,j) for i in bits(u) for j in bits(c))
        highest = max(v,highest)
        if v >= 268:
            need.append(u)
    need.sort()
    assert highest == 301 and len(need) == len(set(need)) == 2640
    six = [u for u in need if u.bit_count() == 6]
    common = [u for u in six if not u & code((10,11,20))]
    yes = sum(u >> 21 & 1 for u in common)
    assert (len(six),len(common)-yes,yes) == (784,167,97)
    print("All heights, height six, and the two slices:",len(need),len(six),len(common)-yes,yes)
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
    print("Integer witnesses:", bounded)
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
