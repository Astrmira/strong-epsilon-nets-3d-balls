"""用整数重算论文所列七组球迹，并核对三组分数匹配及论文附录的十行权重项。"""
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


def sphere_vertex_traces(pts, r):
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
        if 0 <= r-len(inside) <= 4:
            for chosen in combinations(indices, r-len(inside)):
                traces.add(tuple(sorted((*inside, *chosen))))
    require(full_rank, "样本不仿射张成三维空间")
    return traces, flat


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
    for n in (5, 8, 12):
        total, bound = pair_budget(n, cyclic_facets(n))
        require(total == bound, "循环多胞体没有达到等号")
    total, bound = pair_budget(12, product_facets(3, 4))
    require(total <= bound, "多边形乘积的维面上界不成立")
    print("三组对偶匹配、论文附录的十个权重项与四维维面计数均已核对。")


if __name__ == "__main__":
    run()
