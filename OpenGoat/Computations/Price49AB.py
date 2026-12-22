"""Integer certificates for OpenGoat ce59370d0194. See Price49AB.md."""
from Price50F import verify


if __name__ == "__main__":
    # OpenGoat ce59370d0194. The t filter never restricts w.
    verify("Price49AB", 2, "dd6b492d8e682b3baf58bcb436afb3ac02561b56420ec9c4efff6d304368b6c4",
           1875, lambda s: s.bit_count()>=4 and not s & ((1<<2)|(1<<22)), 49,
           lambda t: True)
