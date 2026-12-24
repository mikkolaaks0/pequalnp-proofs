"""Integer certificates for OpenGoat c91acc555b44. See Price48KF.md."""
from Price50F import verify
from Price49A import clear, D, area, data, WIDTH


if __name__ == "__main__":
    # OpenGoat c91acc555b44. The t filter never restricts w.
    # Each record uses only cell prices. The remaining 55 entries are zero.
    raw = data("Price48KF", 12, "b455f907a51858ee5a978510d2c48d01aaf6df1501d25d5035bf83526e2dae20", 17959)
    assert all(not any(raw[(i*WIDTH+501)*4:(i+1)*WIDTH*4]) for i in range(17959))
    del raw
    verify("Price48KF", 12, "b455f907a51858ee5a978510d2c48d01aaf6df1501d25d5035bf83526e2dae20",
           17959, lambda s: s.bit_count()==3 and clear(s).bit_count() in (14,15) and not (area(s,clear(s)) & ~D), 48,
           lambda t: (t.bit_count(),clear(t).bit_count()) in ((5,10),(6,8),(6,9)))
