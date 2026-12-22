"""Integer certificates for OpenGoat 49ffe0323d5a. See Price48AS.md."""
from Price50F import verify


if __name__ == "__main__":
    # OpenGoat 49ffe0323d5a. The t filter never restricts w.
    verify("Price48AS", 1, "a6bf04166c1b88b5714b9b0a91f44ff26b36bcf0cb58bd1866e68787470654a9",
           486, lambda s: s.bit_count()==3 and not s & (1<<2) and s & (1<<4), 48,
           lambda t: 8 <= t.bit_count() <= 12)
