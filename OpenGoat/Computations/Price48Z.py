"""Integer certificates for OpenGoat 39056ee35592. See Price48Z.md."""
from Price50F import verify


def shapes():
    from collections import Counter
    from RowEight import rectangles
    known = {(4,12), (5,10), (6,8), (6,9), (7,7), (8,6), (10,5)}
    high = Counter()
    count = 0
    for t, col in rectangles():
        x, c = t.bit_count(), col.bit_count()
        assert 13*x + 2*c <= 60 + x*x and x*(c + 1) <= 60
        assert 11*c + 2*x <= 50 + c*c
        if x*c >= 47:
            assert (x, c) in known
            high[x,c] += 1
        count += 1
    assert count == 360905 and set(high) == known
    print("All shapes with area >= 47:", sorted(high.items()))


if __name__ == "__main__":
    shapes()
    # OpenGoat 39056ee35592. The t filter never restricts w.
    verify("Price48Z", 1, "aa40b774027c3393faf878b443a3f6ef518faa59496ac67c48aa3102a019a82f",
           448, lambda s: s.bit_count()==8, 48,
           lambda t: True)
