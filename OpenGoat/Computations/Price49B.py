"""Check all gain-49 pairs without row 4 in s, OpenGoat 9aa35676e46b.

The only changed hypothesis relative to 81e482a7cdea is 4 not in s.
Both branches use the same domain, charge formula and verifier.
"""
from Price49A import verify


if __name__ == "__main__":
    verify("Price49B", 2, "65e598b8755d45a3b4becfd4aa86873718fa52c7d56cd15e0c2f061ebb5a9798",
           2553, lambda s: s >> 22 & 1 and not (s >> 2 & 1) and not (s >> 4 & 1), 49)
