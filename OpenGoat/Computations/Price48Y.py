"""Integer certificates for OpenGoat 022513c41fb8. See Price48Y.md."""
from Price50F import verify


if __name__ == "__main__":
    # OpenGoat 022513c41fb8. The t filter never restricts w.
    verify("Price48Y", 2, "1a88f8c4f9cfa60ff91250d5fde322434bbe0611ee21ff14f964fddfef969b37",
           1682, lambda s: s.bit_count()==7, 48,
           lambda t: True)
