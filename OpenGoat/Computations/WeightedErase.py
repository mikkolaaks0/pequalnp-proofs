"""An exhaustive check of OpenGoat 6142e35cd672 using integer bit masks.

Run python -B WeightedErase.py with assertions enabled. No dependencies.
The ground set omits point 0 only for the row closure.
"""

M = [34636833,35719234,37884036,42213640,50872848,69345793,71581730,76022852,83921032,68227344,138938625,142643714,151068708,135413832,136578192,276906113,285345026,269748740,271061032,272670800,553914433,538452098,539017476,541132296,545392688]
D = [[5,0,0,3,0,3,0,0,0,3,7,0,0,12,4,8,0,10,8,0,4,0,7,0,0,0,5,12,0,12],[8,7,0,0,11,8,6,0,8,0,2,0,0,2,0,5,0,0,6,11,5,0,0,0,6,0,0,0,9,3],[2,6,8,0,5,1,7,6,0,4,3,6,5,0,3,2,3,6,0,7,1,6,6,0,5,0,6,8,6,8],[3,0,0,8,0,7,0,4,7,0,8,9,5,0,0,1,6,0,0,0,8,12,0,11,0,0,9,0,7,0],[5,0,0,8,0,0,7,0,0,5,4,7,0,8,0,8,10,7,0,0,3,4,0,0,0,8,0,12,0,7],[2,8,0,7,3,3,0,3,4,9,0,6,5,7,8,1,7,6,4,0,1,7,8,0,3,1,0,7,6,5],[1,7,9,5,0,2,5,0,6,5,0,4,7,5,7,2,5,5,0,7,1,0,5,7,6,1,6,0,6,5],[4,0,0,0,3,0,0,4,8,13,6,10,0,0,11,2,10,0,0,0,8,0,0,11,4,3,8,0,0,0]]
R = [(8,0),(0,0),(1,0),(2,0),(3,0),(3,1),(4,0),(5,0),(4,2),(0,2),(2,1),(5,1),(5,2),(1,2),(6,0),(1,1),(4,1),(2,2),(7,0),(7,2),(0,1),(3,2),(6,1),(7,1),(6,2)]
Q = [25,26,27,28,29,15,16,17,18,19,5,8,6,9,7,10,12,14,11,13,0,4,3,2,1,20,24,23,22,21]
ALL = (1<<30)-1


def bits(v):
    while v:
        t = v & -v
        yield t.bit_length()-1
        v -= t


def weight(i,j):
    k, t = R[i]
    for _ in range(t):
        j = Q[j]
    return D[k][j] if k<len(D) else 0


def test():
    if not __debug__:
        raise RuntimeError("Enable assertions")
    assert len(M)==len(R)==25 and len(Q)==30
    assert len(D)==8 and all(len(row)==30 for row in D)
    assert sorted(Q)==list(range(30))
    weights = [[weight(i,j) for j in range(30)] for i in range(25)]
    # For every possible column mask, its row closure is unique.
    masks = {ALL}
    for i in range(1,25):
        masks |= {a & ~M[i] for a in masks}
    largest = biggest = erased = 0
    above = stable = qualifying = 0
    hist = {}
    witness = None
    fail = None
    for a in sorted(masks):
        rows = [i for i in range(1,25) if not a & M[i]]
        prefix = [ALL]
        for i in rows:
            prefix.append(prefix[-1] & ~M[i])
        assert prefix[-1] == a
        col = list(bits(a))
        subtotal = [sum(weights[i][j] for j in col) for i in rows]
        score = sum(subtotal)
        largest = max(largest,score)
        if score < 233:
            continue
        above += 1
        suffix = ALL
        count = 0
        for k in reversed(range(len(rows))):
            i = rows[k]
            if prefix[k] & suffix == a:
                count += 1
                stable += 1
                after = score-subtotal[k]
                assert after == sum(weight(l,j) for l in rows if l != i for j in col)
                biggest = max(biggest,score)
                if after > erased:
                    erased = after
                    witness = (rows,i,col,score,after)
                if score > 262 or after > 232:
                    fail = (rows,i,col,score,after)
            suffix &= ~M[i]
        if count:
            qualifying += 1
            hist[score] = hist.get(score,0)+1
    print("Closed sets, heavy sets:",len(masks),above)
    print("Qualifying heavy sets, stable erasures:",qualifying,stable)
    print("Highest score overall, qualified, erased:", largest,biggest,erased)
    print("Extremal deletion witness:",witness)
    print("Histogram:",sorted(hist.items()))
    if fail:
        print("Counterexample:",fail)
        raise AssertionError(fail)
    print("all conditions verified")


if __name__=="__main__":
    test()
