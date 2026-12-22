"""Integer certificates for OpenGoat 866de78bfcb5. See Price48AR.md."""
from Price50F import verify


if __name__ == "__main__":
    # OpenGoat 866de78bfcb5. The t filter never restricts w.
    verify("Price48AR", 2, "fadd1257cf30f665650a0e5d5c863624c1e67f0fca15cbf9802b47c10df8f363",
           2042, lambda s: s.bit_count()==4 and s & (1<<2) and s & (1<<15) and not s & (1<<11), 48,
           lambda t: t.bit_count()==4)
