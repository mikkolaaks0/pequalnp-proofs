"""Integer certificates for OpenGoat 8882a32cb51d. See Price48BA.md."""
from Price50F import verify


from RowEight import M
from Price49A import starters, clear, bits, area, D, ROW, rectangles


def check_geometry():
    # The six consecutive classes of five lines partition all points.
    assert len(M) == 25
    assert all(0 <= m < 1<<30 for m in M)
    assert all(((m >> (5*i)) & 31).bit_count() == 1
               for m in M for i in range(6))
    assert all((M[a] & M[b]).bit_count() == 1
               for a in range(25) for b in range(a))
    triples = [s for s in starters() if s.bit_count() == 3
               and not s & 4 and s & 16 and s not in (1042, 2066)]
    assert sorted(triples) == [18 | 1<<k for k in (15, 22, 24)]
    ds = [D & ~area(s, clear(s)) for s in triples]
    count = 0
    for t, c in rectangles():
        if t & ROW or t.bit_count() != 7:
            continue
        assert c.bit_count() <= 7
        b = area(t, c)
        for d in ds:
            if (d & b).bit_count() == 48:
                assert c.bit_count() == 7 and (b & ~d).bit_count() == 1
                count += 1
    assert count == 829
    print("Seven by seven with exactly one lost cell:", count)


if __name__ == "__main__":
    check_geometry()
    # OpenGoat 8882a32cb51d. The t filter never restricts w.
    verify("Price48BA", 1, "949184f9d8b36c30a7da6b31efb0e985e376b3eb931c8ed6df3da748dd907cd8",
           829, lambda s: s.bit_count()==3 and not s & (1<<2) and s & (1<<4) and s not in (1042,2066), 48,
           lambda t: t.bit_count()==7)
