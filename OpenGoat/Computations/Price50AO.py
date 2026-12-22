"""Integer certificates for OpenGoat bc9e8f1cbb31. See Price50AO.md."""
from Price50F import verify


if __name__ == "__main__":
    # OpenGoat bc9e8f1cbb31. The t filter never restricts w.
    verify("Price50AO", 1, "1c2a71d4a1aef46116d0fe678bdd51efaa5dcba02ade01e7a5d4a0055e441829",
           1486, lambda s: s.bit_count()==4 and s & (1<<2) and s & (1<<4), 50,
           lambda t: not t & (1<<2))
