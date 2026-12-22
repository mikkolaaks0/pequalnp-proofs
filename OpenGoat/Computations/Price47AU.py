"""Integer certificates for OpenGoat c6186db16cdd. See Price47AU.md."""
from Price50F import verify


if __name__ == "__main__":
    # OpenGoat c6186db16cdd. The t filter never restricts w.
    verify("Price47AU", 3, "7295903f94055bd072e77d293e48fc03f257999b3d006e2cf6838703f1ea61d3",
           3674, lambda s: s.bit_count() <= 2, 47,
           lambda t: not t & ((1<<24)|(1<<20)) and t & (1<<9))
