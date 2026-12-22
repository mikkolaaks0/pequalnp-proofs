"""Integer certificates for OpenGoat 623df2361de3. See Price49Q.md."""
from Price50F import verify


def check_closure_bound():
    from Price49A import rectangles
    count, bound, short = 0, 0, 0
    for u, c in rectangles():
        rows, cols = u.bit_count(), c.bit_count()
        assert rows * (cols + 1) <= 60
        bound = max(bound, (rows - 1) * cols)
        if rows <= 4:
            short = max(short, rows * cols)
        count += 1
    assert short == 48
    print("maximum at height at most four:", short)
    assert (count, bound) == (360905, 45)
    print("closed rectangles, maximum with one row deleted:", count, bound)


if __name__ == "__main__":
    check_closure_bound()
    # OpenGoat 623df2361de3. The t filter never restricts w.
    verify("Price49Q", 2, "5c68403ed6c53b9b909c9f387140b0a665ad28a1908b96f80ada86adde16a3ae",
           2147, lambda s: s.bit_count() == 3 and not s & ((1<<2)|(1<<22)), 49,
           lambda t: t.bit_count() > 4)
