"""Integer certificates for OpenGoat 47743512b5e0. See Price49AD.md."""
from Price50F import verify


if __name__ == "__main__":
    # OpenGoat 47743512b5e0. The t filter never restricts w.
    verify("Price49AD", 2, "2eb676ac0c55c56b7ff214bf2e43bf856a1c7fbca4ee9d8bd25b76aedc34dbb9",
           1751, lambda s: s.bit_count()==2 and not s & ((1<<2)|(1<<22)), 49,
           lambda t: True)
