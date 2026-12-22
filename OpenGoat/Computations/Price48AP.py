"""Integer certificates for OpenGoat b24fe5e7a9dd. See Price48AP.md."""
from Price50F import verify


if __name__ == "__main__":
    # OpenGoat b24fe5e7a9dd. The t filter never restricts w.
    verify("Price48AP", 1, "97288369f42ef3d97cfed6c2cb82a53b43522ac1c0d8cb29053fdc271a6c4545",
           987, lambda s: s.bit_count()==4 and s & (1<<2) and s & (1<<11) and not s & (1<<4) and not s & (1<<10) and not s & (1<<15), 48,
           lambda t: t.bit_count()==4)
