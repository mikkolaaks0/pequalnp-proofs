"""Integer certificates for OpenGoat 3e94997401b2. See Price50AM.md."""
from Price50F import verify


if __name__ == "__main__":
    # OpenGoat 3e94997401b2. The t filter never restricts w.
    verify("Price50AM", 2, "38c463a643ac178823f78f5af7514fdd1ba5f16ec82300a75f97769a61882e7d",
           2577, lambda s: s.bit_count()==4 and s & (1<<2) and not s & (1<<4), 50,
           lambda t: not t & (1<<2))
