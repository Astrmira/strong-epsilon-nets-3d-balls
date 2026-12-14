"""用整数核对置换表的三维球、平面椭圆实现，并逐条枚举合法路径。"""

from itertools import product


def require(ok, message, *args):
    if not ok:
        raise ValueError(f"{message}，参数为 {args}")


def make_table(radices, moves):
    # 地址按最低位在前的顺序存储。每条线指定一个移到末位的数字。
    words = list(product(*map(range, radices)))
    current = {w: h for h, w in enumerate(words)}
    moves = iter(moves)
    layers = []
    for i, m in enumerate(radices):
        layer, after = {}, {}
        for w in words:
            if w[i] != 0:
                continue
            left, right = w[:i], w[i + 1:]
            line = [current[left + (z,) + right] for z in range(m)]
            j = next(moves)
            order = list(range(m))
            order.append(order.pop(j))
            pi = [order.index(z) for z in range(m)]
            layer[left, right] = line, pi
            for y, z in enumerate(order):
                after[left + (y,) + right] = line[z]
        require(set(after.values()) == set(current.values()), "标签不守恒", i)
        layers.append(layer)
        current = after
    require(next(moves, None) is None, "存在多余的置换参数")
    return words, {h: t for t, h in current.items()}, layers


def all_queries(words, outputs, layers, copies):
    for start, a in enumerate(words):
        for end, t in outputs.items():
            hits, stops, legal = 0, 1 << start, True
            for i, alpha in enumerate(a):
                line, pi = layers[i][t[:i], a[i + 1:]]
                got = sum(1 << line[z] for z in range(alpha + 1, len(line))
                          if pi[z] == t[i] or min(pi[z], t[i]) >= z)
                require(not hits & got, "各层收集的标签有重复", a, t, i)
                hits |= got
                stops |= 1 << line[pi.index(t[i])]
                if pi[alpha] == t[i]:
                    require(got == 0, "跟随原标签时收集到了其他点", a, t, i)
                if pi == sorted(pi):
                    interval = line[alpha + 1:t[i] + 1]
                    require(got == sum(1 << h for h in interval), "区间不匹配", a, t, i)
                elif pi[alpha] != t[i]:
                    legal = False
            if copies and a[0] == t[0]:
                require(all(w[0] == a[0] for h, w in enumerate(words) if hits >> h & 1),
                        "跨副本收集", a, t)
            yield start, end, hits, stops if legal else None


def check_signs(radices, words, outputs, queries):
    # 取 C=256，写成 w_h=1/X_h、T(v)=Y_v/Q。直接清除几何测试的正分母。
    weights, weight = [], 1
    for m in radices:
        weights.append(weight)
        weight *= 16 * 3 ** (m - 1)
    exponent = 3 * (weight // 16)
    q = 256 ** exponent

    def digits(w):
        return [b * 3**z for b, z in zip(weights, w)]

    xs = [256 ** (4 * (1 + sum(digits(w)))) for w in words]
    ys = {h: sum(256 ** (exponent - 3 * e) for e in digits(t))
          for h, t in outputs.items()}
    require(len(set(xs)) == len(set(ys.values())) == len(words), "编码发生碰撞")
    count = 0
    for start, end, hits, _ in queries:
        u, s = 16 * xs[start], ys[end]
        c = u * u + 1
        require(4 < c, "原点未严格落在单位球内", start)
        for h, x in enumerate(xs):
            y = ys[h]
            ball = ((c - 4*u*x) * (q*q + y*y) * (q*q + s*s)
                    + 8 * (x * (s-y) * q)**2)
            ellipse = c * (c - 4*u*x) * (q+s)**2 + (2*u*x*(y-s))**2
            sign = -1 if hits >> h & 1 else 1
            require(sign * ball > 0, "球的符号错误", start, end, h)
            require(sign * ellipse > 0, "椭圆的符号错误", start, end, h)
            count += 2
    return count


def propagate(layers, good, bad, initial):
    # 未保留的标签可以作为中途停靠点，初始时只有好标签可以出发。
    scores = {h: x for h, x in enumerate(initial) if good >> h & 1}
    for layer in layers:
        after = scores.copy()
        for line, pi in layer.values():
            if pi != sorted(pi):
                continue
            for y, h in enumerate(line):
                if bad >> h & 1:
                    continue
                for alpha, source in enumerate(line):
                    if source not in scores:
                        continue
                    interval = line[alpha + 1:y + 1]
                    if any(bad >> k & 1 for k in interval):
                        continue
                    value = scores[source] + sum(good >> k & 1 for k in interval)
                    after[h] = max(after.get(h, value), value)
        scores = after
    return scores


def check_paths(n, layers, queries):
    # 逐个枚举空、未选、已选三种状态。先在全部查询上计算 Φ，再核对受限路径。
    for states in product(range(3), repeat=n):
        good = sum(1 << h for h, v in enumerate(states) if v == 1)
        bad = sum(1 << h for h, v in enumerate(states) if v == 2)
        cost = [0] * n
        for a, _, hits, _ in queries:
            if not hits & bad:
                cost[a] = min(cost[a], -(hits & good).bit_count())
        for initial in (cost, [7*h % 11 - 5 for h in range(n)]):
            brute = {}
            for a, end, hits, stops in queries:
                if stops is None or states[a] != 1 or (stops | hits) & bad:
                    continue
                value = initial[a] + (hits & good).bit_count()
                brute[end] = max(brute.get(end, value), value)
            scores = propagate(layers, good, bad, initial)
            require(scores == brute, "递推与逐条路径不一致", states)
            if initial is cost:
                require(all(v <= 0 for v in scores.values()), "负初值抵消失败", states)
                gain = sum(scores[h] - cost[h] for h in range(n) if states[h] == 1)
                require(0 <= gain <= -sum(cost[h] for h in scores if states[h] == 1),
                        "总增益越界", states)
    return 3**n


def cases():
    for moves in product(range(2), repeat=4):
        yield (2, 2), moves, False
    for suffix in product(range(3), repeat=2):
        yield (2, 3), (1, 1, 1) + suffix, True
    yield (3, 2), (0, 1, 1, 1, 1), False
    yield (3, 3), (2, 0, 2, 1, 2, 2), False


if __name__ == "__main__":
    tables = signs = patterns = 0
    for radices, moves, copies in cases():
        words, outputs, layers = make_table(radices, moves)
        queries = list(all_queries(words, outputs, layers, copies))
        signs += check_signs(radices, words, outputs, queries)
        patterns += check_paths(len(words), layers, queries)
        tables += 1
    print(f"通过 {tables} 张置换表、{signs} 个精确几何符号和 {patterns} 组三态配置的核验。")
