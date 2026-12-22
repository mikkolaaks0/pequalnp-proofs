"""Integer certificates for OpenGoat 6ca3acd28f62. See Price48X.md."""
from Price50F import verify


if __name__ == "__main__":
    # OpenGoat 6ca3acd28f62. The t filter never restricts w.
    verify("Price48X", 4, "614d2441def12cd6c11dc0034bc59cdae1d310b18296f1db4c954b40deaa647c",
           5744, lambda s: s in ((1 << 1) | (1 << 10), (1 << 1) | (1 << 11)), 48,
           lambda t: True)
