"""用已知四维凸多胞体的维面顶点表核对定理 32.2a 中的双计数。"""

from itertools import combinations


def pair_budget(n, facets):
    """输入为合法四维凸多胞体的完整维面表，返回加权和及其上界。"""
    facets = tuple(frozenset(f) for f in facets)
    assert n >= 5 and all(len(f) >= 4 for f in facets)
    assert len(set(facets)) == len(facets) and set.union(set(), *facets) == set(range(n))
    edges = set()
    nonedge_incidences = 0
    for pair in combinations(range(n), 2):
        common = [f for f in facets if set(pair) <= f]
        if common and frozenset.intersection(*common) == frozenset(pair):
            edges.add(pair)
        else:
            assert len(common) <= 2
            nonedge_incidences += len(common)
    # 两个不同维面若有至少三个共同顶点，其交是二维面。
    ridges = {a & b for a,b in combinations(facets, 2) if len(a & b) >= 3}
    assert all(sum(g <= f for f in facets) == 2 for g in ridges)
    assert n - len(edges) + len(ridges) - len(facets) == 0
    total = missed = 0
    for f in facets:
        k = len(f)
        e = sum(set(pair) <= f for pair in edges)
        h = sum(g <= f for g in ridges)
        assert k - e + h == 2
        total += k*(k-3)
        missed += k*(k-1)//2 - e
    assert missed == nonedge_incidences <= 2*(n*(n-1)//2-len(edges))
    assert total <= 2*n*(n-3)
    for r in range(3,n+1):
        m = sum(len(f) >= r for f in facets)
        s = max(4,r)
        assert m*s*(s-3) <= 2*n*(n-3) and m*r*r <= 8*n*(n-3)
    return total, 2*n*(n-3)


def cyclic_facets(n):
    """四维循环多胞体的维面由循环次序中两条不交的相邻边组成。"""
    ring = [frozenset((u,(u+1)%n)) for u in range(n)]
    return {a|b for a,b in combinations(ring,2) if a.isdisjoint(b)}


def product_facets(a,b):
    """两个凸多边形的笛卡尔积，每个维面由一个因子的边和另一个因子组成。"""
    assert a >= 3 and b >= 3
    return ([{i*b+j for i in (u,(u+1)%a) for j in range(b)} for u in range(a)]
            + [{i*b+j for j in (v,(v+1)%b) for i in range(a)} for v in range(b)])
