"""Integer certificates for OpenGoat 7baa622840a9. See Price50AL.md."""
from Price50F import verify


def check_small():
    from itertools import combinations
    from RowEight import M, close, clear
    from Price49A import starters
    assert len(M) == 25 and all(u.bit_count() == 6 for u in M)
    assert all((u & v).bit_count() == 1 for u,v in combinations(M, 2))
    universe = [2, 4, 10, 11, 15, 22, 24]
    chosen = {2} | {2 | (1 << i) for i in universe}
    assert chosen == {s for s in starters() if s.bit_count() <= 2}
    assert all(clear(s) and close(clear(s)) == s for s in chosen)
    print("All eight allowed s are closed.")


if __name__ == "__main__":
    check_small()
    # OpenGoat 7baa622840a9. The t filter never restricts w.
    verify("Price50AL", 3, "79508ca4cebf517449ce4b657e7b3b6a4cc48777cf633549e5bd9fca4fc5a1c0",
           3413, lambda s: s.bit_count() <= 2, 50,
           lambda t: not t & (1<<2))
