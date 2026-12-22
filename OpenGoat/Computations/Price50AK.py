"""Integer certificates for OpenGoat 23370055221a. See Price50AK.md."""
from Price50F import verify


if __name__ == "__main__":
    # OpenGoat 23370055221a. The t filter never restricts w.
    verify("Price50AK", 1, "e4c0b41d67077244e1c5fd42599335e7814150ccb05f49b15f0b60e1df28cb3a",
           67, lambda s: s == 4230166, 50,
           lambda t: not t & (1<<2) and t.bit_count() <= 5)
