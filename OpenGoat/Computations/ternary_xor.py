"""XOR isolation after deleting one of the eight dependent columns.

Reconstruct the lex systems with ternary_codes.py and ternary_peel.py.
Vertex numbers are global (0..20). The printed identities work even
when the two columns peeled in round one are restored.
"""
from functools import reduce
from itertools import combinations
from operator import xor
from ternary_peel import triples, H, incidence, avoiding, layers

STALLED = ("01062460", "02062460", "03062460")


def restricted(code):
    rows = triples(code)
    stars = incidence(rows)
    active = avoiding(stars, H)
    steps, core = layers(stars, H)
    assert (active, steps, core) == (0x3db50, [0x50], 0x3db00)
    # The sum of the core columns is zero on every vertex.
    assert sorted((h & core).bit_count() for h in stars) == [0]*9+[2]*12
    return {i:t for i,t in enumerate(rows) if active >> i & 1}


def show_xors():
    if not __debug__:
        raise RuntimeError("Enable assertions")
    rows = restricted(STALLED[0])
    assert all(restricted(code) == rows for code in STALLED)
    print("identical restricted systems:", *STALLED)
    print("index, local triple ijk, global triple")
    for t,(a,b,c) in rows.items():
        print(t, str(a)+str(b-7)+str(c-14), a,b,c)
    print("first cut 4 6; binary dependency 0x3db00")
    # Exhaust the ten-column kernel as an independent cross-check.
    stars = incidence(triples(STALLED[0]))
    dependencies = [z for z in range(0x3db51) if not z & ~0x3db50
                    and all(not (col & z).bit_count() % 2 for col in stars)]
    assert dependencies == [0, 0x3db00]
    for omit in rows:
        if not (0x3db00 >> omit & 1):
            continue
        mask = 0x3db50 ^ (1 << omit)
        print("drop", omit, "unit column : vertices XORed")
        for t in rows:
            if t == omit:
                continue
            group = next(combo for size in range(1,22)
                         for combo in combinations(range(21),size)
                         if reduce(xor, (stars[v] for v in combo)) & mask == 1 << t)
            assert all(sum(v in rows[j] for v in group) % 2 == int(t == j)
                       for j in rows if j != omit)
            print(t, ":", *group)


if __name__ == "__main__":
    show_xors()
