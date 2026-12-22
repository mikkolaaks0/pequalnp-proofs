"""Integer certificates for OpenGoat add0fc9a6747. See Price47J.md."""
from Price50F import verify


if __name__ == "__main__":
    # OpenGoat add0fc9a6747. The t filter never restricts w.
    verify("Price47J", 6, "3e10fa1b609d6aedfaff728c29c5a9a395caba82157666a36b3d0544996927f9",
           8145, lambda s: s.bit_count()<=2 or s.bit_count()>=6, 47,
           lambda t: t & (1<<24))
