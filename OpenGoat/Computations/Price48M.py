"""Integer certificates for OpenGoat d1eb37acdc48. See Price48M.md."""
from Price50F import verify


if __name__ == "__main__":
    # OpenGoat d1eb37acdc48. The t filter never restricts w.
    verify("Price48M", 2, "c27974386f885f3e0368163ea89917b2d001ed3a90588a2231a2409284432606",
           2195, lambda s: s == (1 << 1) | (1 << 24), 48,
           lambda t: t.bit_count() <= 6)
