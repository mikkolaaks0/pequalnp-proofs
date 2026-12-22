"""Integer certificates for OpenGoat 91e20422000a. See Price49AA.md."""
from Price50F import verify


if __name__ == "__main__":
    # OpenGoat 91e20422000a. The t filter never restricts w.
    verify("Price49AA", 1, "a45f73e2b5e80272bc3df08265a8f04b3e0e7289f883ff4aafd0df207c5eeb88",
           617, lambda s: s.bit_count()==1 and not s & ((1<<2)|(1<<22)), 49,
           lambda t: True)
