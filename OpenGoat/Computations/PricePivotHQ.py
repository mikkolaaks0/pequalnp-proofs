"""Check high-weight pivots in OpenGoat 5498734833e4.

Use python -B PricePivotHQ.py with assertions enabled in this folder.
Only RowEight.py and the companion XZ data files are needed.
"""
from array import array
from hashlib import sha256
from pathlib import Path
import lzma
import sys
from RowEight import M, LINES, bits, code, clear, rectangles

WIDTH = 655
CAP = 1_000_000
COUNT = 2032
W = 36495263540900635817293982934160498952810257108673224885159311970183108068994314675640407921461537678048413732673410680671591444820710105865880614553672004737040081267167937415423233586147609447443810025678152823075886125443476533321701445562353769510613081676740810045223695319072833125459006651007274510633134775241978259714753527556371943979249948107395101657663325712123998655198181460721215115370176350411038655169010391481244556644645207445459048488897274534693448912342142645030264718052834213156672442962322871099105143900890065537381518675650644507998856795152132044483382856185887258937650066376730140994611895627891975290524263390206426308852471083290505433030077634546982855841885952213697811252014258249518524624265870532416465901496390428507232336085656210964624621982319714253556364775760198062877600300951248492103365824159192047296923008791560122629756739444161312734393858926460272640
CELLS = [(i,j) for i in range(25) for j in bits(LINES ^ M[i])]
INDEX = dict(zip(CELLS, range(600)))


def inside(u,c):
    for i in bits(u):
        for j in bits(c):
            yield INDEX[i,j]
        yield 600+i
    for j in bits(c):
        yield 625+j


def data(prefix, pieces, digest, count):
    # Each part has four byte planes of equal length, from low to high.
    raw = bytearray()
    for part in range(pieces):
        z = Path(__file__).with_name(f'{prefix}{part}.xz')
        q = lzma.decompress(z.read_bytes())
        assert len(q) % (4 * WIDTH) == 0
        n = len(q) // 4
        d = bytearray(len(q))
        for i in range(4):
            d[i::4] = q[i*n:(i+1)*n]
        raw.extend(d)
    assert len(raw) == count * WIDTH * 4
    assert sha256(raw).hexdigest() == digest
    return raw



def check():
    if not __debug__:
        raise RuntimeError("Enable assertions")
    def weight(i, j):
        return (W >> (4*(30*i+j))) % 16
    active = {(i,j) for i in range(25) for j in range(30) if weight(i,j)}
    assert len(active) == 451 and all(i and (i,j) in INDEX for i,j in active)
    assert sum(weight(i,j) for i,j in active) == 3070
    # Also check the geometric interpretation of the 451 cells.
    openings = (code((0,1,5,6,13,23)),442385,2687109)
    target = {(i,j) for i,j in CELLS if i}
    for r in openings:
        target.difference_update((i,j) for i in bits(r) for j in bits(clear(r)))
    assert active == target
    assert 279*11 < sum(weight(i,j) for i,j in active)
    # Enumerate exactly the nonempty relative closures that omit row 0,
    # by intersecting the clear-column sets of rows 1 through 24.
    masks = {LINES}
    for b in M[1:]:
        masks.update([c & ~b for c in masks])
    pivots = []
    relative = []
    max_score = 0
    for c in masks:
        r = code(i for i in range(1,25) if not M[i] & c)
        assert clear(r) == c
        if not r or not c:
            continue
        relative.append((r,c))
        score = sum(weight(i,j) for i in bits(r) for j in bits(c))
        max_score = max(max_score, score)
        if score >= 280:
            pivots.append(r)
    pivots.sort()
    assert len(pivots) == len(set(pivots)) == COUNT
    print("Maximum score and number of heavy pivots:", max_score, COUNT)
    raw = data("PricePivotHQ", 2, "667c20f872b67cdce4ae5ca9c653570f6f249840705412b31da258c1407bb60e", COUNT)
    weights = array("I")
    assert weights.itemsize == 4
    weights.frombytes(raw)
    if sys.byteorder == "big":
        weights.byteswap()
    assert max(weights)*WIDTH < 1<<31
    demands = []
    for h,r in enumerate(pivots):
        c = clear(r)
        y = weights[h*WIDTH:(h+1)*WIDTH]
        remaining = active - {(i,j) for i in bits(r) for j in bits(c)}
        assert all(not a or x in remaining for a,x in zip(y,CELLS))
        assert not any(y[600:])
        val = sum(y)
        assert val > 10 * CAP
        demands.append(val)
    print("minimum and maximum demand:", min(demands), max(demands))
    rects = list(rectangles())
    assert len(rects) == 360905
    # First-stage exclusions hold against every full maximal rectangle.
    # A rectangle covering a nonzero row can be enlarged to such a block.
    postponed = {5,300,543,1386}
    excluded = {r for h,r in enumerate(pivots) if h not in postponed}
    def test(indices, blocks):
        n = len(indices)
        # Repack the selected records consecutively. A sum of at most
        # WIDTH prices stays below the high bit by the bound above.
        one = ((1 << (32*n)) - 1) // ((1<<32) - 1)
        bias = one * ((1<<31) - 1 - CAP)
        top = one << 31
        packed = []
        for j in range(WIDTH):
            lane = b''.join(raw[4*(h*WIDTH+j):4*(h*WIDTH+j+1)] for h in indices)
            packed.append(int.from_bytes(lane, 'little'))
        count = 0
        for u,c in blocks:
            cost = sum(packed[j] for j in inside(u,c))
            assert not (cost + bias) & top, u
            count += 1
        return count * n

    direct = [h for h in range(COUNT) if h not in postponed]
    first = test(direct, rects)
    assert len(direct) == len(excluded) == 2028
    # In a hypothetical cover no first-stage pivot can occur, in any
    # position. Test the four postponed pivots against all remaining
    # nonempty row-0-free relative closures, including one another.
    remaining = [(u,c) for u,c in relative if u not in excluded]
    assert len(relative) == len(remaining) + len(excluded)
    second = test(sorted(postponed), remaining)
    print("Relative closures, remaining:",len(relative),len(remaining))
    print("Two stages:",first,second)
    print("eligible loads checked:",first+second)
    print("All eligible loads <=",CAP)


if __name__ == "__main__":
    check()
