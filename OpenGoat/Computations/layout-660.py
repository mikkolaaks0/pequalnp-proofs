"""Support obstruction to layout 660. Run with Python 3.10+.

No solver, downloaded proof, or nonstandard module is required at replay.
The records specify particular instances of the three necessary conditions
described in layout-660.md. The proof steps were discovered using Glucose
via PySAT. The checker verifies each one using only the preceding clauses.
"""


def clauses(side, records):
    """Emit only necessary conditions on nonzero entries, never converses."""
    if side not in ("A", "B"):
        raise ValueError(side)
    numbers, cnf = {}, []

    def var(*key):
        return numbers.setdefault(key, len(numbers) + 1)

    def output(t, word, i):
        if not set(word) <= set("012xyzab") or len(word) > 3 or i not in range(3):
            raise ValueError((word, i))
        if t == "B":
            # Its colour-zero matrices are exactly its blank matrices.
            word = word.replace("a", "0").replace("b", "x")
        return var("out", t, word, i)

    for record in records.split():
        tag, body = record[0], record[1:]
        if tag == "D":
            # No single nonzero term in the linear dependence.
            x, y, z = (output(side, body, i) for i in range(3))
            cnf.extend([[-x, y, z], [x, -y, z], [x, y, -z]])
            continue
        i = int(body[-1])
        if tag == "O":
            word = body[:-1]
            if word.count("a") + word.count("b") > 1:
                raise ValueError("two blanks in an observation")
            x, y = output("A", word, i), output("B", word, i)
            if set(word) <= set("xyzb" + str(i)):
                cnf.extend([[x], [y]])
            else:
                cnf.append([-x, -y])
            continue
        if tag not in ("A", "B"):
            raise ValueError(tag)
        pre, after = body[:-1].split(":")
        change, post = after[:2], after[2:]
        # If X and Y differ by u*v, only the suffix and the output
        # row affect u, and only the prefix affects v.
        d, h = ("a", "b") if tag == "A" else ("0", "x")
        factors = {d+h: ("U", "V"), "1y": ("m", "V"), "2z": ("n", "V"),
                   "1"+d: ("M", "l"), "y"+h: ("M", "L"),
                   "2"+d: ("N", "r"), "z"+h: ("N", "R")}
        if tag == "A":
            factors["0x"] = ("U", "W")
        u, v = factors[change]
        x, y = (output(tag, pre + e + post, i) for e in change)
        p, q = var("u", tag, post, u, i), var("v", tag, pre, v)
        # Both zero implies p*q=0. Exactly one zero implies p*q!=0.
        cnf.extend([[x, y, -p, -q], [-x, y, p], [-x, y, q],
                    [x, -y, p], [x, -y, q]])
    return cnf, numbers


def replay(cnf, bound, steps):
    """Justify every new clause by reverse unit propagation (RUP)."""
    if not steps or steps[-1] != []:
        raise ValueError("the last clause must be empty")
    for line, clause in enumerate(steps, 1):
        if any(type(x) is not int or not 1 <= abs(x) <= bound for x in clause):
            raise ValueError(("literal outside range", line))
        true = {-x for x in clause}
        if len(true) != len(clause) or any(-x in true for x in true):
            raise ValueError(("repeated or complementary literal", line))
        while True:
            size = len(true)
            for known in cnf:
                missing = [x for x in known if -x not in true]
                if not missing:
                    break
                if len(missing) == 1:
                    true.add(missing[0])
            else:
                if size == len(true):
                    raise ValueError(("failed unit propagation", line, clause))
                continue
            break
        cnf.append(clause)


def check(side, records, steps):
    cnf, numbers = clauses(side, records)
    count = len(cnf)
    replay(cnf, len(numbers), steps)
    print(f"{side}: {len(numbers)} variables, {count} initial clauses, "
          f"{len(steps)} checked RUP clauses, contradiction.")


A_RECORDS = """
D0 O00 O01 O02 O22 Ox1 Da Oa0 Oa1 Ob2 D00 O000 O001 O002 O010 O012 O020 D0x O0x0 O0x1
O0x2 O0y0 O0y2 O0z0 D0a O0a0 O0a1 O0a2 O0b0 O0b1 O0b2 D10 O101 O102 D11 O110 O111 O112
O121 O1x1 D1y O1y0 O1y1 O1y2 O1z1 D1a O1a1 O1a2 O1b0 O1b1 O1b2 O201 O202 O212 O220 O221
O2x0 O2x1 O2x2 O2y2 D2a O2a1 O2a2 D2b O2b0 O2b1 O2b2 Ox02 Dx1 Ox11 Ox12 Oxx2 Oxy2 Dxa
Oxa0 Oxa2 Oy00 Dy2 Oy22 Oyy0 Oya0 Dz0 Oz00 Oz01 Oz02 Dz1 Oz11 Oz12 Dz2 Oz20 Oz21 Oz22
Ozx0 Ozx2 Ozz0 Dza Oza0 Oza1 Oza2 Ozb1 Da0 Oa00 Oa10 Oa20 Oax0 Oay0 Db0 Ob00 Ob02 O0000
O00y0 O00a0 O00a1 O00b0 O00b1 O01y0 O01a0 O01b0 O02x0 O02y0 O02z0 O02a0 D02b O02b0 O02b1
D0x0 O0x00 O0x01 O0x02 O0xy0 O0xz0 D0xa O0xa0 O0xa1 O0xb0 O0xb2 O0y00 O0yx0 O0yy0 O0ya0
O0z00 D0zx O0zx0 O0zx1 O0zx2 O0zy0 O0zz0 D0za O0za0 O0za1 O0za2 O0zb0 O0zb1 O0a01 O0ay0
O0b01 O0b10 O0b20 D111 O1111 O1112 O1121 D11y O11y0 O11y1 O11y2 O11z1 O11b1 O1212 D12a
O12a0 O12a1 O12a2 D12b O12b0 D1y1 O1y11 O1y12 O1y21 D1yy O1yy0 O1yy1 O1yy2 O1yz1 O1ya1
O1yb1 D1z1 O1z10 O1z11 O1z12 D1zx O1zx0 O1zx1 O1zx2 O1zy0 D1za O1za0 O1za1 O1za2 O1zb1
D1a1 O1a11 O1a12 O1ay2 O1b11 O2002 D202 O2021 O2022 O20a2 O21y2 O21a0 O2201 O2202 O2220
O2222 O22x0 O22x1 O22y2 O22z0 D22a O22a0 O22a1 O22a2 D22b O22b0 O22b1 O22b2 O2x02 D2x2
O2x21 O2x22 O2xx2 O2xy2 O2xa2 O2yy2 O2ya0 O2z01 O2z02 O2zx0 O2zz0 D2za O2za0 O2za1 O2za2
D2zb O2zb0 O2zb1 O2zb2 O2a01 O2a20 O2ax1 O2ay2 Ox000 Ox0x0 Ox0y0 Ox101 Ox102 Dx1x Ox1x1
Ox1x2 Ox212 Ox2y2 Oxz00 Dxz1 Oxz11 Oxz12 Oxza0 Oxa00 Oxax0 Oxay0 Oa1x0 Oa2x0 A:ab2 A:2a2
A0:ab0 A0:1y0 A0:1a0 A0:ab1 A0:0x1 A0:ab2 A0:0x2 A0:1y2 A1:ab0 A1:0x0 A1:1a0 A1:yb0
A1:ab1 A1:0x1 A1:ab2 A1:1a2 A2:ab0 A2:1a0 A2:2a0 A2:ab1 A2:0x1 A2:2a1 A2:0x2 A2:1y2
Ax:1a0 Ax:2a0 Ax:1a1 Ay:2a0 Az:1a0 Az:2a0 Az:ab1 Az:2a1 Aa:0x0 Aa:1a0 Aa:yb0 Aa:0x1
A00:ab0 A00:ab1 A01:ab0 A01:1y0 A02:ab0 A02:2z0 A02:ab2 A0x:ab0 A0x:ab2 A0z:ab0 A0z:ab1
A0a:yb0 A11:1y0 A11:2z1 A12:ab0 A12:1a0 A12:yb0 A12:ab1 A12:1y2 A12:yb2 A1y:1y0 A1y:ab1
A1z:1a0 A1z:ab1 A22:ab0 A22:ab1 A2z:ab0 A2z:ab1 Ax1:0x0 Ax1:0x2 Ax2:ab0 Ax2:1y2 Axz:1a0
Axa:0x0 Axa:yb0 Axa:0x1 A:ab01 A:2z01 A:2a01 A:ab02 A:0x02 A:2z02 A0:ab01 A2:2z01
A2:2a01 A2:0x02 A2:2z02 Ax:1a00 Ax:1a01 A:0x10 A:1a10 A:2a10 A:2z12 A0:ab10 A0:1a10
A1:1a10 A1:yb10 A1:2a10 A1:zb10 A1:2z12 A:0x20 A:2a20 A:1y21 A0:ab20 A0:2a20 A1:1y21
A2:0x20 A2:2a20 A:1ax0 A:2ax0 A:2ax1 A0:2zx0 A2:2zx0 A2:2ax1 Ax:1ax0 Ax:1ax1 Aa:1ax0
Aa:2ax0 A0:2zy0 A1:2zy0 A1:1yy2 A1:1ay2 A1:2ay2 A2:1yy2 A2:2ay2 A0:2zz0 A2:2zz0 A:1ya0
A:1aa0 A:2za0 A:2aa0 A:2za1 A:0xa2 A:2za2 A0:1ya0 A0:2za0 A0:2za2 A1:2za0 A1:2za1
A2:1aa0 A2:yba0 A2:2za0 A2:2aa0 A2:zba0 A2:0xa2 Ax:2za0 A:1ab0 A:2ab0 A0:2ab0 A1:1ab1
A1:2ab1 Ax:2ab0 B:0x1 B:202 B0:1y0 B0:2z0 B0:0x1 B0:0x2 B0:1y2 B1:0x0 B1:1y0 B1:0x1
B1:101 B1:2z1 B1:0x2 B1:102 B1:yx2 B2:0x0 B2:200 B2:0x1 B2:201 B2:0x2 B2:1y2 Bx:0x2
Bx:1y2 Bz:2z0 Bz:200 Bz:0x1 Bz:101 Bz:201 Bz:0x2 Bz:102 B0x:1y0 B0x:2z0 B0x:0x1 B0x:0x2
B0z:0x1 B0z:0x2 B11:2z1 B11:1y2 B12:102 B1y:0x1 B1y:2z1 B1y:1y2 B1z:1y0 B1z:0x1 B1z:101
B1z:0x2 B1z:102 B20:0x2 B22:0x0 B22:2z0 B22:0x1 B22:201 B22:0x2 B22:202 B2x:0x2 B2z:0x0
B2z:0x1 B2z:0x2 Bx1:0x1 Bx1:0x2 B:1y00 B:2z00 B:2z01 B:2001 B:2z02 B0:1y00 B0:2z00
B0:2000 B0:0x01 B0:2z01 B0:2001 B1:2z00 B1:2z01 B1:2z02 B2:1y00 B2:2z01 B2:2001 B2:2z02
B:1012 B:2z12 B1:0x11 B1:1y12 B1:1012 Bx:2z12 B1:1y21 B2:2020 B2:0x21 B2:2021 B2:0x22
B:2zx0 B:20x0 B:2zx1 B:20x1 B0:1yx0 B0:2zx0 B0:2zx1 B0:20x1 B0:zxx1 B1:2zx0 B2:2zx0
B2:2zx1 B2:20x1 B2:0xx2 B:1yy0 B:10y2 B0:1yy0 B0:2zy0 B1:1yy0 B1:10y2 B2:0xy2 B2:1yy2
B0:2zz0 B2:2zz0 B:10zx1
"""
B_RECORDS = """
D00 O000 D0x O0x1 O0a0 O0a2 O0b0 O0b2 Dx0 Ox00 Ox02 Oxx1 Oxx2 Oa00 Oa01 Oax0 Ob01 Obx1
D000 O0000 D00x O00a0 O00a1 O00a2 O00b0 O00b1 O00b2 D0x0 O0x00 D0xx O0xa0 O0xa1 O0xa2
O0xb0 O0xb1 O0xb2 O0a00 O0a01 O0a02 O0ax0 O0ax1 O0ax2 O0b01 O0b02 O0bx1 O0bx2 Dz00 Oz000
Dz0x Oz0a0 Oz0a1 Oz0b0 Oz0b1 Oza00 Oza02 Ozax0 Ozax2 Ozbx2 A0:ab0 A0:ab2 Ax:0x2 Aa:0x0
Aa:0x1 Ab:0x1 A00:ab0 A00:ab1 A00:ab2 A0x:ab0 A0x:ab1 A0x:ab2 A0a:0x0 A0a:0x1 A0a:0x2
A0b:0x1 A0b:0x2 Az0:ab0 Az0:ab1 Aza:0x0 Aza:0x2 A:abx1 A:0xx1 A0:abx1 A0:abx2 Az:abx2
"""
A_STEPS = [[-11], [-40], [-124], [-148], [-153], [-158], [-159], [-167], [-202], [-215], [-228],
    [-236], [-423], [-424], [-425], [-426], [13,429], [13,430], [13,431], [13,432], [433],
    [434], [22,435], [22,-436,-437], [-22,436], [-22,437], [41,44,-438], [42,45,-429],
    [24,36,-440], [69,72,-441], [46,442,-443], [70,438], [70,441], [47,438], [47,443],
    [95,98,-447], [79,429], [79,452], [81,440], [81,447], [103,-436,-454], [-103,436],
    [-103,454], [-450,455,-456], [450,-455], [-455,456], [113,457], [113,454],
    [118,-450,-458], [-118,450], [-118,458], [131,-436,-459], [-131,436], [-131,459],
    [136,-450,-460], [-136,450], [-136,460], [149,438], [149,461], [-462], [-436,465,-466],
    [436,-465], [-465,466], [-154,467], [154,-467], [468], [168,172,-438], [176,178,-469],
    [186,188,-471], [475], [204,207,-429], [476], [229,234,-438], [-436,477,-478],
    [436,-477], [-477,478], [247,480], [247,479], [261,267,-481], [286,438], [286,487],
    [305,438], [305,489], [348,352,-490], [380,384,-491], [407,492,-493], [494,495,-496],
    [412,440], [412,496], [418,-436,-497], [-418,436], [-418,497], [-498], [-436,499,-500],
    [436,-499], [-499,500], [-501,502], [501,-502], [235,237,-503], [-454,492,-509],
    [-492,509], [454,-492], [238,-511,516], [240,-520,523], [442,-513,-525], [-442,525],
    [-442,513], [87,-432,-526], [-87,526], [-87,432], [180,528], [407,-454,-525],
    [-407,525], [-407,454], [502,529], [454,502], [182,532], [328,533], [328,447],
    [395,535], [395,451], [184,536], [69,-430,-537], [-69,537], [-69,430], [95,-430,-539],
    [-95,539], [-95,430], [176,-537], [-176,537], [186,-539], [-186,539], [230,474,-543],
    [494,-539,-548], [-494,539], [-494,548], [551,552], [444,551], [5,554], [5,555],
    [6,556], [6,557], [23,558], [23,559], [27,560], [27,559], [49,554], [49,565], [49,566],
    [49,567], [58,568], [58,565], [80,561], [80,572], [82,562], [82,572], [102,561],
    [102,576], [107,562], [107,576], [139,560], [139,577], [139,573], [139,578], [129,554],
    [129,577], [129,566], [129,579], [130,561], [130,577], [239,558], [239,580], [241,560],
    [241,580], [248,568], [248,583], [287,554], [287,585], [277,568], [277,585], [308,554],
    [308,586], [308,566], [308,587], [335,561], [335,590], [335,556], [335,592], [357,561],
    [357,593], [375,561], [375,594], [404,554], [404,595], [563,596], [555,563], [571,597],
    [555,571], [177,596], [177,559], [187,597], [187,559], [187,601], [187,602], [314,608],
    [314,565], [326,614], [326,572], [88,615], [88,555], [88,616], [88,557], [90,617],
    [90,555], [179,619], [179,559], [181,615], [181,559], [588,621], [572,588], [64,622],
    [64,555], [175,622], [175,559], [183,624], [183,559], [396,625], [396,572], [329,626],
    [329,572], [185,627], [185,559], [222,628], [222,606], [-438,-582,223,95,99,-447,234],
    [598,599,-32,95,99,-447,-222,604], [438,186,189,29,99,234], [186,99,-222,-447,189,29],
    [-438,44,-222,-588], [617,618,-588,-447,-222], [29,-559,438], [-559,438], [438,-222],
    [430,162], [559,-222], [188,189,186,-474], [491,381,380], [380,-617,-572,-615,-438,382],
    [90,-572,350,539,382,-615,-438,129,-554], [99,95,-438,96], [-588,-222],
    [-78,-380,350,-430,373,-572,97,129], [95,99,-438,97], [387,-617,-615,383,-554,373,-572],
    [352,349,348], [-377,373,-554,383], [-381,350,-554,-572,129,-430,97,382],
    [343,373,-554,380,129,-572,377,97,-438,-452,387], [98,97,-554,-572], [-222],
    [-33,-429,-559,-554], [-21,-559,-554,-438], [561,-447,-555,78,-373,-539],
    [-95,-373,-555,78,-554,99,97], [-373,78,-572,99,97,-554], [-377,438,373,-554],
    [438,373,-572,-615,-554,-555,78], [590,-341], [-33,-559,-554], [78,99,-572,97,-554],
    [-341,438,-554], [438,-615,-572,-554], [-559,-561,-554], [341,381,97,-554,-572],
    [381,97,-554,-572], [-341,539,373,-617,-572,-554,-528,-447], [559,97,-572,-554],
    [97,-572,-554], [380,384,382], [-377,382,-554], [382,-572,-554], [373,-572,-554],
    [377,351,-594,383,-572,-615], [-572,-554], [-377,-554], [487,271,-562],
    [517,519,-435,-565,-622,512,514,436,539,-562], [-304,-565,-597,539],
    [436,-271,156,-432,-72,304,69,95], [-436,238,22,470,-454], [441,-561,69],
    [436,-565,-435,156,-72,304,69,95,-98,261], [-37,559,-440],
    [51,281,-565,37,-561,69,-436], [454,-561], [32,-161,77,559,-580,-554,-333,90],
    [-32,-438,559], [-196,-580,-561,-429],
    [-569,267,-532,-441,269,-558,-586,481,-430,81,-71,-587,309,-579,130,-567],
    [-90,-436,69,-558,-565,37,-532,261,-615,-561,304,96,572], [-565,-561,-554],
    [-580,-561,-554], [-248,-441,-522,565], [275,-441,-533,-583,-562,-585,565], [-561,-554],
    [580,565,-533,-441,494,26,25,-82,472,156,188,-98,69,22,470,-454], [-196,-503,559],
    [-441,156,69,539,-597,-533,580,26,25,-82,472,188,22,470,-454], [-554],
    [-80,-261,-565,309,95], [481,269,262,-261], [-333,-564], [-387,-564], [-571,-447,88],
    [-565,95,436,69,156,-98,-597], [248,275,-562,-533,565], [32,-604,-191,90], [-32],
    [-169,90], [-347,572,-536,-447], [136,-450], [-337,-451,-521,574],
    [572,-447,157,-450,95,-536], [590,-617,-572,539,564,-615], [387,350,-598,-572,-617],
    [-387,539,-615,-572], [90,-450,96], [333,387,-602,-599,-618,-572],
    [387,-615,447,-602,-599,-618], [-90,96], [-387,-447,618,599,539], [103,25,565,-533],
    [-325,520,572], [572,565], [565], [539,-447,341,564,-572,-348], [-90], [-447,-572],
    [373,-350,-572], [-373,-572], [-572], []]

B_STEPS = [[-9], [-22], [-24], [-34], [-47], [-53], [-56], [-70], [-74], [-76], [80], [81],
    [10,12,-82], [17,82], [17,83], [-84], [-23,85], [23,-85], [25,86], [25,87], [88],
    [35,38,-86], [36,39,-82], [89], [48,51,-86], [49,52,-82], [-90], [-54,57], [54,-57],
    [-55,58], [55,-58], [92], [71,73,-86], [-93], [-75,77], [75,-77], [85,94], [85,95],
    [8,94], [8,96], [57,61,-94], [58,62,-97], [77,97], [77,98], [-57,-82], [94,-82], [86],
    [-77], [-58], []]


if __name__ == "__main__":
    check("A", A_RECORDS, A_STEPS)
    check("B", B_RECORDS, B_STEPS)
