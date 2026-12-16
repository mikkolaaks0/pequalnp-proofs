"""All maximal nonincidence completions for the four cells in 68d4bfecac14."""
from collections import Counter
from itertools import combinations
from ag25_inventory import clear_rows, clear_columns
from ag25_marked import code, bits

CELLS = [(1, 0), (2, 0), (6, 4), (7, 4)]


def completions(cells):
    r = code({i for i, j in cells})
    c = code({j for i, j in cells})
    available = clear_columns(r)
    if available & c != c:
        return
    optional = available & ~c
    subset = optional
    while True:
        t = c | subset
        s = clear_rows(t)
        if clear_columns(s) == t:
            yield s, t
        if not subset:
            return
        subset = (subset - 1) & optional


def check():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    for cells in combinations(CELLS, 3):
        boxes = set(completions(cells))
        top = sorted((s, t) for s, t in boxes if s.bit_count() == 6 and t.bit_count() == 9)
        assert len(boxes) == 615 and len(top) == 2
        print(cells, top)
    boxes = set(completions(CELLS))
    sizes = Counter(s.bit_count() * t.bit_count() for s, t in boxes)
    largest = [(s, t) for s, t in boxes if s.bit_count() * t.bit_count() == max(sizes)]
    assert len(boxes) == 230 and max(sizes) == 50 and len(largest) == 1
    print("area counts", sorted(sizes.items()))
    print("unique largest", [list(bits(side)) for side in largest[0]])


if __name__ == "__main__":
    check()
