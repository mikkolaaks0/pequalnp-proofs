"""Integer certificates for OpenGoat b5a01cc96090. See Price50E.md."""
from Price50F import verify


if __name__ == "__main__":
    # OpenGoat b5a01cc96090. The t filter never restricts w.
    verify("Price50E", 1, "2ec43b58bf36918fcab1578873c9da2a7242ff906fb8b68d2b9261e95ed0174c",
           769, lambda s: s.bit_count()==5 and not s & (1<<2), 50,
           lambda t: not t & ((1<<10)|(1<<2)|(1<<9)))
