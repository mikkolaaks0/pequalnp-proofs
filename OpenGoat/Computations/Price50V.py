"""Integer certificates for OpenGoat 13a65586d233. See Price50V.md."""
from Price50F import verify


if __name__ == "__main__":
    # OpenGoat 13a65586d233. The t filter never restricts w.
    verify("Price50V", 1, "619643d825fbe3aea05abca38e72c471448c61a88fb727d1133f0f0435ab61c4",
           52, lambda s: s == 20974614, 50,
           lambda t: not t & (1<<2) and t.bit_count() <= 5)
