"""用整数重算论文所列球迹、极值下界与分数匹配。"""
from ast import literal_eval
from fractions import Fraction
from itertools import combinations
import json
from pathlib import Path
import re

from facet_pair_budget import cyclic_facets, pair_budget, product_facets

ROOT = Path(__file__).resolve().parents[1]
DATA = ROOT / "lean" / "EpsNets3D"
CASES = [(6, 3, 19), (7, 3, 24), (8, 3, 36), (9, 3, 48), (19, 4, 310), (28, 5, 843), (25, 6, 838)]
INTEGER = r"(?:\(-[0-9]+\)|[0-9]+)"
NODE = re.compile(r"\.node\s+(\[[\d,\s]*\])\s+\((" + (r",\s*".join([INTEGER] * 5)) + r")\)")


def require(condition, message):
    if not condition:
        raise ValueError(message)


def declaration(text, name):
    match = re.search(r"(?m)^def " + re.escape(name) + r" : [^\n]*? := (.+?)(?=\n\s*\n|\Z)", text, re.S)
    if not match:
        raise ValueError(f"未找到声明 {name}")
    return match[1].strip()


def paper_matching():
    source = ROOT / "paper/main.tex"
    if not source.is_file():
        source = ROOT.parent / "main.tex"
    tex = source.read_text(encoding="utf8")
    table = tex.split(r"\label{tab:p19-dual}")[0].rsplit(r"\begin{tabular}", 1)[1]
    entries = re.findall(r"\$\\\{([0-9,\\\s]+)\\\}\$\s*&\s*\$(\d+)\$", table)
    require(len(entries) == 10, "论文中的十九点实例应列出十条带权球迹")
    return {tuple(map(int, re.findall(r"\d+", e))): int(w) for e, w in entries}


def sphere_vertex_traces(pts, r, *, empty_facets=None):
    """用全秩四元组枚举球参数排列的顶点，以整数判定球幂的符号。"""
    def dot(u, v):
        return sum(x*y for x, y in zip(u, v))

    def cross(u, v):
        a, b, c = u
        x, y, z = v
        return b*z-c*y, c*x-a*z, a*y-b*x

    q = [dot(p, p) for p in pts]
    differences = [[tuple(y-x for x, y in zip(p, t)) for t in pts] for p in pts]
    traces, flat = set(), set()
    full_rank = False
    for indices in combinations(range(len(pts)), 4):
        i, j, k, l = indices
        delta = differences[i]
        u, v, w = delta[j], delta[k], delta[l]
        vw, wu, uv = cross(v, w), cross(w, u), cross(u, v)
        den = dot(u, vw)
        if den == 0:
            flat.add(indices)
            continue
        full_rank = True
        # num / den 为两倍球心。乘分母的符号可全程使用整数。
        num = tuple((q[j]-q[i])*a+(q[k]-q[i])*b+(q[l]-q[i])*c for a, b, c in zip(vw, wu, uv))
        sign = 1 if den > 0 else -1
        powers = [(den*(q[t]-q[i])-dot(num, d))*sign for t, d in enumerate(delta)]
        boundary = tuple(t for t, value in enumerate(powers) if value == 0)
        require(boundary == indices, "外接球顶点存在额外的边界点")
        inside = [t for t, value in enumerate(powers) if value < 0]
        if empty_facets is not None and not inside:
            empty_facets.add(indices)
        if 0 <= r-len(inside) <= 4:
            for chosen in combinations(indices, r-len(inside)):
                traces.add(tuple(sorted((*inside, *chosen))))
    require(full_rank, "样本不仿射张成三维空间")
    return traces, flat


def indexed_values(source, name, n):
    """读取按有限下标列出的 Lean 整数元组，并核对末项的通配分支。"""
    match = re.search(r"(?m)^def " + re.escape(name) + r"\b[^\n]*\n  match [^\n]*\n((?:  \|[^\n]+\n)+)", source)
    require(match is not None, f"缺少下标表 {name}")
    rows = re.findall(r"(?m)^  \|\s*(\d+|_)\s*=> (.+)$", match[1])
    require([i for i, _ in rows] in ([str(i) for i in range(n-1)] + ["_"],
                                       [str(i) for i in range(n)]), f"下标表不完整：{name}")
    return [literal_eval(raw) for _, raw in rows]


def missing_subsets(n, size, triples):
    return sum(not any(triple in triples for triple in combinations(subset, 3))
               for subset in combinations(range(n), size))


def check_critical_cases():
    files = ROOT / "lean/critical/HuaKongLean/Campaigns/Ball3DEpsNet"
    source = (files / "Challenge.lean").read_text(encoding="utf8")
    modules = {9: "TetrahedralAndSeparations.lean", 10: "FrontierBreakthroughs.lean"}
    for n, count, k in [(9, 54, 36), (10, 71, 54)]:
        pts = indexed_values(source, f"pointsP{n}_3_optimal", n)
        require(len(set(pts)) == n, "新构造含重合点")
        proof = (files / "Lemmas" / modules[n]).read_text(encoding="utf8")
        balls = indexed_values(proof, f"h{n}KillerBalls{k}", k)
        edges = indexed_values(proof, f"h{n}KillerTriples{k}", k)
        require(len(set(edges)) == k, "覆盖证书含重复球迹")
        for (d, ((x, y, z), m)), edge in zip(balls, edges):
            actual = tuple(i for i, (a, b, c) in enumerate(pts)
                           if (d*a-x)**2 + (d*b-y)**2 + (d*c-z)**2 < m)
            require(d > 0 and m > 0 and len(edge) == 3 and actual == edge, "有理开球在全样本上的迹不符")
        all_traces, flat = sphere_vertex_traces(pts, 3)
        require(not flat and len(all_traces) == count and set(edges) <= all_traces, "三点球迹总表不符")
        require(missing_subsets(n, 4, set(edges)) == 0, "存在不含证书三元组的四元组")
        print(f"{n} 点极值样本共有 {count} 条三点球迹，其中 {k} 条已覆盖所有四元组。")
    data = json.loads((ROOT / "code/finite-supplement.json").read_text(encoding="utf8"))
    for n, count, missed in [(11, 81, 26), (12, 97, 62)]:
        pts = [tuple(p) for p in data["threshold_points"][str(n)]]
        require(len(pts) == len(set(pts)) == n, "补充样本点数不符")
        edges, flat = sphere_vertex_traces(pts, 3)
        require(not flat and len(edges) == count, "补充样本的球迹数不符")
        require(missing_subsets(n, 4, edges) == missed and missing_subsets(n, 5, edges) == 0,
                "四元组或五元组的覆盖数不符")
        print(f"{n} 点样本的 {count} 条三点球迹覆盖所有五元组，故命中数至少为 {n-4}。")
    pts = literal_eval(declaration((DATA / "CertDataSmall.lean").read_text(encoding="utf8"), "n19r4_pts"))
    empty = set()
    sphere_vertex_traces(pts, 4, empty_facets=empty)
    rows = data["empty_matching"]
    weights = {tuple(edge): Fraction(num, den) for edge, num, den in rows}
    require(len(empty) == 65 and len(rows) == len(weights) == 12, "空外接球或对偶支撑数不符")
    require(all(e in empty and w > 0 for e, w in weights.items()), "空球匹配含无效项")
    require(all(sum(w for e, w in weights.items() if i in e) == 1 for i in range(19)), "空球匹配顶点负载不符")
    require(sum(weights.values()) == Fraction(19, 4), "空球匹配目标值不符")
    print("十九点样本的六十五条空球边界迹中，十二项有理匹配的总权重为 19/4。")


def run():
    extra = json.loads((ROOT / "code/extra-balls.json").read_text(encoding="utf8"))
    for n, r, count in CASES:
        prefix = f"n{n}r{r}_"
        file = "CertDataExtra.lean" if n == 9 else ("CertDataSmall.lean" if r < 5 else "CertDataGrail56.lean")
        text = (DATA / file).read_text(encoding="utf8")
        pts = literal_eval(declaration(text, prefix + "pts"))
        require(len(pts) == len(set(pts)) == n, "点集基数或互异性不符")
        tree = declaration(text, prefix + "traceBST")
        traces = set()
        nodes = [(literal_eval(raw), literal_eval("(" + values + ")")) for raw, values in NODE.findall(tree)]
        require(len(nodes) == tree.count(".node"), "未能读取全部证明树节点")
        for indices, ball in [*nodes, *([] if n == 9 else extra[prefix[:-1]])]:
            edge = tuple(indices)
            d, cx, cy, cz, m = ball
            require(d > 0 and m > 0, "缩放或平方半径无效")
            if (n, r) == (25, 6):
                room = d * 10**7 - abs(cx)
                require(room > 0 and m <= room**2, "见证球超出规定的开板条")
            actual = tuple(i for i, (x, y, z) in enumerate(pts)
                           if (d*x-cx)**2 + (d*y-cy)**2 + (d*z-cz)**2 < m)
            require(len(edge) == r and actual == edge and edge not in traces, "完整球迹不一致或重复")
            traces.add(edge)
        require(len(traces) == count, "球迹数目不符")
        candidates, flat = sphere_vertex_traces(pts, r)
        require(traces == candidates, "有理球见证与全部排列顶点给出的球迹不一致")
        if n == 25:
            require(flat == {(4, 19, 20, 23)}, "二十五点样本的共面四元组不符")
            require(all(-631*pts[t][0]-964*pts[t][1]+835*pts[t][2] == 13040
                        for t in (4, 19, 20, 23)), "共面四点的平面方程不符")
            positive = tuple(i for i, (x, y, z) in enumerate(pts) if -631*x-964*y+835*z > 13040)
            require(positive == (5, 8, 13, 14, 22, 24) and positive in candidates, "共面四点正侧的六点球迹不符")
            source = (DATA / "BallInventory.lean").read_text(encoding="utf8")
            rows = literal_eval(source.split("n25r6_extraBalls :", 1)[1].split(":=", 1)[1].split("def inventoryEntries", 1)[0].strip())
            require(json.loads(json.dumps(rows)) == extra["n25r6"], "补充的 58 个 Lean 球与 JSON 数据不一致")
        if r >= 4:
            weights = literal_eval(declaration(text, prefix + "dualWeights"))
            scale = int(declaration(text, prefix + "dualScale"))
            support = {tuple(e): w for e, w in weights}
            require(scale > 0 and len(support) == len(weights), "分母或对偶支撑无效")
            require(all(e in traces and w > 0 for e, w in support.items()), "对偶权重无效")
            loads = [sum(w for e, w in support.items() if i in e) for i in range(n)]
            require(loads == [scale]*n, "各点负载应等于一")
            require(Fraction(sum(support.values()), scale) == Fraction(n, r), "对偶总权重不符")
            if n == 19:
                require(scale == 4 and support == paper_matching(), "论文表格与证书不一致")
        print(f"{n} 个点，阈值 {r}，已核对 {count} 条完整开球迹。")
    check_critical_cases()
    for n in (5, 8, 12):
        total, bound = pair_budget(n, cyclic_facets(n))
        require(total == bound, "循环多胞体没有达到等号")
    total, bound = pair_budget(12, product_facets(3, 4))
    require(total <= bound, "多边形乘积的维面上界不成立")
    print("原有三组对偶匹配、附录表格和四维维面计数均已核对。")


if __name__ == "__main__":
    run()
