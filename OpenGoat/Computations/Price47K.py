"""Integer certificates for OpenGoat df5723ac79a2. See Price47K.md."""
from Price50F import verify


def check_distribution():
    from collections import Counter
    from Price49A import D, area, clear, rectangles, starters
    hist = Counter()
    candidates = [area(t, c) for t, c in rectangles()
                  if t >> 9 & 1 and not t & ((1 << 1) | (1 << 20) | (1 << 24))]
    for s in starters():
        if s.bit_count() >= 6:
            d = D & ~area(s, clear(s))
            for b in candidates:
                if (d & b).bit_count() == 47:
                    hist[(d & ~b).bit_count()] += 1
    assert hist == {409: 185, 412: 794, 414: 1873, 419: 1614}
    print("cells remaining:", sorted(hist.items()))


if __name__ == "__main__":
    check_distribution()
    # OpenGoat df5723ac79a2. The t filter never restricts w.
    verify("Price47K", 3, "d8df2d98b8717e93b95864f25bad081306563c74ae15cef31c0f5a1cdf6f7313",
           4466, lambda s: s.bit_count()>=6, 47,
           lambda t: not t & ((1<<24)|(1<<20)) and t & (1<<9))
