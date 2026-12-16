"""Integer witness for the single opening H=19469957 in 6a4e8ddd3299.

Read the adjacent .txt with this file and ag25_uniform.py in one directory.
The verifier needs no solver and does not read the previous price data.
"""
from pathlib import Path
from ag25_uniform import D, enumerate_cases, f, rows, columns


H = 19469957


def verify():
    if not __debug__:
        raise RuntimeError("Enable assertions")
    lines = Path(__file__).with_suffix('.txt').read_text(encoding='ascii').splitlines()
    assert lines[0] == "row column weight"
    weight = {}
    residual = set(D) - f(H)
    assert rows(columns(H)) == H and len(f(H)) == 50 and len(residual) == 428
    for line in lines[1:]:
        i, j, w = map(int, line.split())
        assert (i, j) in residual and (i, j) not in weight
        assert 1 <= w <= 4336
        weight[i, j] = w
    b = max(weight.values())
    total = sum(weight.values())
    assert total >= 1000111 + b
    competitors, eligible = enumerate_cases()
    assert H in eligible and len(competitors) == 74480
    costs = {s: sum(weight.get(p, 0) for p in f(s)) for s in competitors}
    peak = max(costs.values())
    maximizing = sorted(s for s in costs if costs[s] == peak)
    assert peak <= 99984
    print("H, support, b, total, surplus:", H, len(weight), b, total, total-1000111-b)
    print("cases, maximum, number maximizing:", len(competitors), peak, len(maximizing))
    print("least maximizing full row mask and its column mask:",
          maximizing[0], columns(maximizing[0]))


if __name__ == "__main__":
    verify()
