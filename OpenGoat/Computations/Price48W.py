"""Integer certificates for OpenGoat c86607bfed82. See Price48W.md."""
from Price50F import verify


if __name__ == "__main__":
    # OpenGoat c86607bfed82. The t filter never restricts w.
    verify("Price48W", 2, "936e9c6b9a9e35bf6b2bfcaae8d4dfc204d5447be42f5a9ad1cbc71dbaaddff4",
           2874, lambda s: s == ((1 << 1) | (1 << 22)), 48,
           lambda t: True)
