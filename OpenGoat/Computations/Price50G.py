"""Integer certificates for OpenGoat f76debebc9ab. See Price50G.md."""
from Price50F import verify


if __name__ == "__main__":
    # OpenGoat f76debebc9ab. The t filter never restricts w.
    verify("Price50G", 1, "1a5fd6c8acd242fc61eceab71592d0734ce42f3d86ac8db5032cd22e8884073a",
           729, lambda s: s.bit_count()==5 and not s & (1<<2), 50,
           lambda t: not t & (1<<10) and t & (1<<2))
