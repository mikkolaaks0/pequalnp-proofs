"""Integer certificates for OpenGoat 94c136a1aea0. See Price47I.md."""
from Price50F import verify


if __name__ == "__main__":
    # OpenGoat 94c136a1aea0. The t filter never restricts w.
    verify("Price47I", 6, "7a94d84be2d7a0d48150823ba3e22c592df327e439201621454f58a383299252",
           8478, lambda s: s.bit_count()<=2 or s.bit_count()>=6, 47,
           lambda t: not t & ((1<<24)|(1<<20)|(1<<9)))
