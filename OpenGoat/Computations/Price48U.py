"""Integer certificates for OpenGoat eb0b34185c1f. See Price48U.md."""
from Price50F import verify


if __name__ == "__main__":
    # OpenGoat eb0b34185c1f. The t filter never restricts w.
    verify("Price48U", 9, "1c444001e3a9701d3f34991c0c2148106c544d2ff15742dfff00661121145922",
           14060, lambda s: s.bit_count() == 5 and not s & (1<<2), 48,
           lambda t: True)
