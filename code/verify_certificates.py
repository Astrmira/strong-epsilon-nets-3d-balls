"""用整数重算论文所列六组球迹，并核对三组分数匹配及论文附录的十行权重项。"""
from ast import literal_eval
from fractions import Fraction
import json
from pathlib import Path
import re

from facet_pair_budget import cyclic_facets, pair_budget, product_facets

ROOT = Path(__file__).resolve().parents[1]
DATA = ROOT / "lean" / "EpsNets3D"
CASES = [(6, 3, 19), (7, 3, 24), (8, 3, 36), (19, 4, 310), (28, 5, 843), (25, 6, 838)]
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
    tex = (ROOT / "paper/main.tex").read_text(encoding="utf8")
    table = tex.split(r"\label{tab:p19-dual}")[0].rsplit(r"\begin{tabular}", 1)[1]
    entries = re.findall(r"\$\\\{([0-9,\\\s]+)\\\}\$\s*&\s*\$(\d+)\$", table)
    require(len(entries) == 10, "论文中的十九点实例应列出十条带权球迹")
    return {tuple(map(int, re.findall(r"\d+", e))): int(w) for e, w in entries}


def run():
    extra = json.loads((ROOT / "code/extra-balls.json").read_text(encoding="utf8"))
    for n, r, count in CASES:
        prefix = f"n{n}r{r}_"
        file = "CertDataSmall.lean" if r < 5 else "CertDataGrail56.lean"
        text = (DATA / file).read_text(encoding="utf8")
        pts = literal_eval(declaration(text, prefix + "pts"))
        require(len(pts) == len(set(pts)) == n, "点集基数或互异性不符")
        tree = declaration(text, prefix + "traceBST")
        traces = set()
        nodes = [(literal_eval(raw), literal_eval("(" + values + ")")) for raw, values in NODE.findall(tree)]
        require(len(nodes) == tree.count(".node"), "未能读取全部证明树节点")
        for indices, ball in [*nodes, *extra[prefix[:-1]]]:
            edge = tuple(indices)
            d, cx, cy, cz, m = ball
            require(d > 0 and m > 0, "缩放或平方半径无效")
            actual = tuple(i for i, (x, y, z) in enumerate(pts)
                           if (d*x-cx)**2 + (d*y-cy)**2 + (d*z-cz)**2 < m)
            require(len(edge) == r and actual == edge and edge not in traces, "完整球迹不一致或重复")
            traces.add(edge)
        require(len(traces) == count, "球迹数目不符")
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
