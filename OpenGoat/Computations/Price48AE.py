"""Integer certificates for OpenGoat 802cda85d5b1. See Price48AE.md."""
from Price50F import verify


if __name__ == "__main__":
    # OpenGoat 802cda85d5b1. The t filter never restricts w.
    verify("Price48AE", 2, "97252139363357492ef5a41ab79982538de00978d700abf87f1290b0314ecf5b",
           2738, lambda s: s == ((1 << 1) | (1 << 15)), 48,
           lambda t: True)
