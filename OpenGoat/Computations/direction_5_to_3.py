"""Check the affine symmetry and the six-slot selection in OpenGoat 744e2255dd78."""

from itertools import combinations, product

MASKS = [
    34636833, 35719234, 37884036, 42213640, 50872848,
    69345793, 71581730, 76022852, 83921032, 68227344,
    138938625, 142643714, 151068708, 135413832, 136578192,
    276906113, 285345026, 269748740, 271061032, 272670800,
    553914433, 538452098, 539017476, 541132296, 545392688,
]
COLUMNS = [
    6, 9, 7, 5, 8, 3, 0, 2, 4, 1, 14, 13, 12, 11, 10,
    27, 26, 25, 29, 28, 20, 21, 22, 23, 24, 17, 16, 15, 19, 18,
]
ROWS_A = {0, 1, 5, 6, 13, 23}
COLS_A = {2, 4, 7, 8, 12, 19, 23, 24, 28}
MARKS = [(14, 14), (15, 19), (17, 7), (18, 18), (21, 21), (22, 28)]
LINE_3 = {2, 5, 13, 16, 24}


def image(i):
    x, y = divmod(i, 5)
    y -= 2
    return 5 * ((3 * x + 4 * y) % 5) + (2 + 3 * x + 2 * y) % 5


def incident(i, j):
    return (MASKS[i] >> j) & 1


def check():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    assert set(map(image, range(25))) == set(range(25))
    assert set(COLUMNS) == set(range(30))
    assert all(incident(i, j) == incident(image(i), COLUMNS[j])
               for i, j in product(range(25), range(30)))
    assert set(map(image, ROWS_A)) == ROWS_A
    assert {COLUMNS[j] for j in COLS_A} == COLS_A
    assert image(2) == 2 and set(map(image, range(5))) == LINE_3
    assert all(i not in ROWS_A | LINE_3 and not incident(i, j) for i, j in MARKS)
    assert all(incident(i, ell) or incident(k, j)
               for (i, j), (k, ell) in combinations(MARKS, 2))
    print("Verified 750 matrix entries, the opening, six marks and all 15 pairs.")


if __name__ == "__main__":
    check()
