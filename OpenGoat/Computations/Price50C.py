"""Integer certificates for OpenGoat 86b11a08f9bc. See Price50C.md."""
from Price50F import verify


if __name__ == "__main__":
    # OpenGoat 86b11a08f9bc. The t filter never restricts w.
    verify("Price50C", 2, "ca29fc219d911e2f9ccf08b12f749025aed531bfdda3a612dff2907c1a5aec8f",
           1670, lambda s: s.bit_count()==4 and not s & ((1<<2)|(1<<4)), 50,
           lambda t: not t & (1<<2))
