"""Integer certificates for OpenGoat 79f2c203d596. See Price48KE.md."""
from Price50F import verify
from Price49A import clear, D, area, data, WIDTH


if __name__ == "__main__":
    # OpenGoat 79f2c203d596. The t filter never restricts w.
    # Each record uses only cell prices. The remaining 55 entries are zero.
    raw = data("Price48KE", 9, "0ae0558a1e9e10f49136762b861f7fcc842fef0f03e6c169a208e08df5e8e2f5", 14349)
    assert all(not any(raw[(i*WIDTH+501)*4:(i+1)*WIDTH*4]) for i in range(14349))
    del raw
    verify("Price48KE", 9, "0ae0558a1e9e10f49136762b861f7fcc842fef0f03e6c169a208e08df5e8e2f5",
           14349, lambda s: s.bit_count()==3 and clear(s).bit_count() in (14,15) and not (area(s,clear(s)) & ~D), 48,
           lambda t: t.bit_count()==4 and clear(t).bit_count()==12)
