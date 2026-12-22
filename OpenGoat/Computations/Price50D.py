"""Integer certificates for OpenGoat 1800147ee436. See Price50D.md."""
from Price50F import verify


if __name__ == "__main__":
    # OpenGoat 1800147ee436. The t filter never restricts w.
    verify("Price50D", 1, "05c9eac99e5a1a138dfe9c1ff1b0799b8c1fc1142c82e703a32cd68a608a1c07",
           516, lambda s: s.bit_count()==5 and not s & (1<<2), 50,
           lambda t: t & (1<<10))
