"""Integer certificates for OpenGoat 0c48fd7e5aac. See Price50AT.md."""
from Price50F import verify


if __name__ == "__main__":
    # OpenGoat 0c48fd7e5aac. The t filter never restricts w.
    verify("Price50AT", 1, "71deeeb3a8294485dbafab5825aa121b0241aa88341b8c1fc1f0516b4ef9a7f9",
           252, lambda s: s.bit_count() == 4 and sum(i for i in range(25) if s & (1<<i))>25, 50,
           lambda t: t & (1<<22) and t.bit_count()<=6 and t & (1<<2))
