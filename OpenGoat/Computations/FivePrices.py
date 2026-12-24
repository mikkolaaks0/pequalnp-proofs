"""Exact integer checks for the five-rectangle case 9990f0183f22.

Run python -B FivePrices.py from the Computations directory. The standard
library suffices. The loops include billions of integer intersections.
"""
from collections import Counter
import hashlib
import lzma
from pathlib import Path
from struct import iter_unpack, unpack_from

from FiveShape import fives, M
from SixWeights import images, residual, options
from RowEight import M as ORIGINAL

DIGEST = "86f61ad16da28472b013f6d3d244911fdc6543d9175ecfd268e30995f5b7ba7f"


def certificates():
    packed = Path(__file__).with_name("FivePrices0.xz").read_bytes()
    b = lzma.decompress(packed)
    assert hashlib.sha256(b).hexdigest() == DIGEST
    i = 0
    for tup in fives():
        e = residual(tup)
        k, n = unpack_from("<HH", b, i)
        i += 4
        changes = list(iter_unpack("<HH", b[i:i+4*n]))
        i += 4*n
        assert all((e >> j) & 1 and 0 < d <= 680 for j,d in changes)
        assert len(set(j for j,d in changes)) == n
        assert 38*680 <= k <= 50*680
        yield e, k, changes
    assert i == len(b)


def verify():
    if not __debug__:
        raise RuntimeError("Enable assertions for the check")
    assert list(M) == list(ORIGINAL)
    openings = images()
    groups = options()
    assert len(openings) == 8160 and sum(map(len,groups.values())) == 262170
    worst = 10**9
    tested = pairs = binary = 0
    caps = Counter()
    for e,k,changes in certificates():
        cap = k//680
        pairs += len(openings)
        caps[cap] += 1
        # The integer division below is used only to prune boxes with
        # area too small to violate the required bound.
        small = all(d==680 for j,d in changes)
        if small:
            binary += 1
            keep = e ^ sum(1<<j for j,d in changes)
            least = 680*(keep.bit_count()-max((keep&o).bit_count() for o in openings))
            for n,blocks in groups.items():
                if n>cap:
                    tested += len(blocks)
                    assert all((keep&r).bit_count()<=cap for r in blocks)
        else:
            # Price 680 on each remaining cell, minus listed reductions.
            # Bit plane q contains precisely the cells whose reduction
            # has bit q. Zero price elsewhere.
            planes = [sum(1<<j for j,d in changes if (d>>q)&1) for q in range(10)]
            def value(t):
                return 680*t.bit_count()-sum(
                    (t & p).bit_count()<<q for q,p in enumerate(planes))
            total = value(e)
            top = 0
            for o in openings:
                u = o & e
                if u.bit_count()*680 > top:
                    top = max(top,value(u))
            least = total-top
            for n,blocks in groups.items():
                if n>cap:
                    tested += len(blocks)
                    for r in blocks:
                        a = r & e
                        if a.bit_count()>cap:
                            assert value(a)<=k
        assert least>7*k
        worst = min(worst,least-7*k)
    assert sum(caps.values()) == 25481
    print("Histogram of floor(k/680):",sorted(caps.items()))
    print("Binary after rescaling:",binary)
    print("Larger block tests:",tested)
    print("Opening image tests:",pairs)
    print("Minimum surplus:",worst)


if __name__ == "__main__":
    verify()
