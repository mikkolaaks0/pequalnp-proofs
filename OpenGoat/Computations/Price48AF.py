"""Integer certificates for OpenGoat 95adbe960c74. See Price48AF.md."""
from Price50F import verify


if __name__ == "__main__":
    # OpenGoat 95adbe960c74. The t filter never restricts w.
    verify("Price48AF", 4, "8335aa99cf09edf919a2934747c4cb7a8997a020e60341b151bcbd1bed8f982f",
           5700, lambda s: s in ((1 << 1) | (1 << 2), (1 << 1) | (1 << 4)), 48,
           lambda t: True)
