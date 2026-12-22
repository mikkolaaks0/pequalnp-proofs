"""Integer certificates for OpenGoat 8a0839a43c70. See Price50AN.md."""
from Price50F import verify


if __name__ == "__main__":
    # OpenGoat 8a0839a43c70. The t filter never restricts w.
    verify("Price50AN", 2, "4502b1548a7727b9797547c435dbe808f760285d7e46b92adfeddd224cfbaf87",
           1976, lambda s: s.bit_count()==4 and s & (1<<4) and not s & (1<<2), 50,
           lambda t: not t & (1<<2))
