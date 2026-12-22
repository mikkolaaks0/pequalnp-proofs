"""Integer certificates for OpenGoat 62354552057e. See Price48N.md."""
from Price50F import verify


if __name__ == "__main__":
    # OpenGoat 62354552057e. The t filter never restricts w.
    verify("Price48N", 1, "54d60d05bc2032e9fc19bcd0053bbfcc18c89ec67d354e2a24f094d1fb581972",
           1448, lambda s: s.bit_count() == 3 and s & (1<<2) and not s & ((1<<4)|(1<<10)), 48,
           lambda t: t.bit_count() > 6)
