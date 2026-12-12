"""用有理数直接核对论文的有限实例。计算只用 Python 标准库。"""
from fractions import Fraction as F
from itertools import combinations, product


def require(ok, message, *args):
    if not ok:
        raise ValueError(f"{message}，参数为 {args}")


def dyadic(value, bits):
    return ((1 << bits) % value.denominator == 0 and abs(value) <= 1 << bits)


def verify(d):
    n, k = 1 << d, 8**d
    delta, m = F(1, 16), 5
    tau, lam = F(1, 2**(m+1)), F(1, 2**(16*k))
    sigma = [F(1, 2**(4*8**j)) for j in range(d+1)]

    # 直接按位展开两个查询参数，不调用递归的证明代码。
    indices = range(n)
    a = [1 + sum(2*sigma[j] * (s >> (d-j) & 1) for j in range(1, d+1))
         for s in indices]
    b = [2**sum(18*8**j * (t >> j & 1) for j in range(d)) for t in indices]
    rows = []
    for i in range(d+1):
        j = d-i
        for u, w in product(range(0, n, 2**(i+1)), range(0, n, 2**(j+1))):
            x, y = a[u]-sigma[j]**3/4, b[w]*sigma[j]**2
            point = (2*tau**2*lam*x, 2*tau*lam*y**2, 2*tau**2*lam**2*y**4)
            require(point[1]**2 == 2*point[2], "未落在柱面上", d, i, u, w)
            require(all(dyadic(v, 22*k) for v in (x, y, y*y)), "平面坐标超出预算", d, i)
            require(all(dyadic(v, 128*(m+1+k)) for v in point), "空间坐标超出预算", d, i)
            rows.append((u, w, 2**i, 2**j, x, y, point))

    size = len(rows)
    require(4*size == (d+3)*n and len({row[-1] for row in rows}) == size, "行数或单射错误", d)
    traces = set()
    for s, t in product(indices, repeat=2):
        A, B = a[s], b[t]
        v = F(1, B**2)
        cx, cy, cz = 2*tau**2*lam*A, 2*tau**3*lam*v, 1-tau**2*v**2
        r2 = cy**2 + cz**2
        require((1-delta)**2 < r2 < 1 and cx**2+cy**2+(1-cz)**2 < r2,
                "半径或公共点约束错误", d, s, t)
        require(all(dyadic(z, 128*(m+1+k)) for z in (cx, cy, cz, r2)),
                "球参数超出预算", d, s, t)
        trace = 0
        for idx, (u, w, width, height, x, y, point) in enumerate(rows):
            hit = u <= s < u+width and w <= t < w+height
            triangle = 0 < x < A and 0 < y < B and x/A+y/B > 1
            trimmed = triangle and 4*y <= B and 1 <= A < 2
            ellipse = (x-A)**2 + (y**2/B**2-1)**2
            power = (point[0]-cx)**2 + (point[1]-cy)**2 + (point[2]-cz)**2 - r2
            require(triangle == trimmed == (ellipse < 1) == (power < 0) == hit,
                    "几何迹与二进关联表不一致", d, s, t, idx)
            require(power != 0 and ellipse != 1, "出现边界相等", d, s, t, idx)
            if hit:
                trace |= 1 << idx
        traces.add(trace)

    def shatters(subset):
        mask = sum(1 << i for i in subset)
        return len({q & mask for q in traces}) == 2**len(subset)

    require(any(map(shatters, combinations(range(size), 2))) and
            not any(map(shatters, combinations(range(size), 3))), "有限迹族的维数错误", d)
    # 穷举每个候选网，直接检验漏网查询的平均数下界。
    for chosen in range(1 << size):
        largest = max((q.bit_count() for q in traces if not chosen & q), default=0)
        require(largest*(n//2) >= size-chosen.bit_count(), "漏网下界错误", d, chosen)
    print(f"深度 {d} 通过，核对了 {size*n*n} 个关联项、{len(traces)} 条不同迹和 {1 << size} 个候选网。")


if __name__ == "__main__":
    for depth in (1, 2, 3):
        verify(depth)
