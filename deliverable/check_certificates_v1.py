#!/usr/bin/env python3
"""Standalone verification of all 81 nonbinary QECC parity/shadow certificates and 810 mutation tests."""
from pathlib import Path
import collections
import copy
import csv
import json
from math import comb

assert __debug__, "Assertions required"
D = Path(__file__).resolve().parent


def mds(n: int, t: int, Q: int) -> list[int]:
    return [1] + [
        comb(n, i) * sum((-1) ** j * comb(i, j) * (Q ** (t - n + i - j) - 1) for j in range(max(0, t - n + i)))
        for i in range(1, n + 1)
    ]


def mac_shadow0(q: int, n: int, k: int, d: int) -> int:
    Q = q * q
    t = d - 1
    A = mds(n, t, Q)
    B = mds(n, n - t, Q)
    assert sum(A) == Q**t and sum(B) == Q ** (n - t)
    assert all(a >= 0 and b >= a and (i >= d or a == b) for i, (a, b) in enumerate(zip(A, B)))
    K = [0] * (n + 1)
    for i, a in enumerate(A):
        if a == 0:
            continue
        x, y = 1, 0
        for j in range(n + 1):
            K[j] += a * x
            z, rem = divmod(((Q - 1) * (n - i) - i - (Q - 2) * j) * x - (Q - 1) * (n - j + 1) * y, j + 1)
            assert rem == 0
            x, y = z, x
    assert K == [Q**t * b for b in B]
    sh = [0] * (n + 1)
    for i, a in enumerate(A):
        if a:
            for j in range(n - i + 1):
                v = a * comb(n - i, j) * (q - 1) ** (n - i - j) * (q + 1) ** j
                for m in range(i + 1):
                    sh[j + m] += v * comb(i, m) * (-1) ** (i - m)
    return sh[0]


def check_cert(c: dict, r: list[str]) -> None:
    q, n, k, d = c["cell"]
    t = c["strength"]
    Q = c["alphabet"]
    l, u, new_u = int(r[3]), int(r[4]), int(r[5])
    assert (q, n, k, l, u, t) == (int(r[0]), int(r[1]), int(r[2]), l, u, new_u)
    assert r[6:] == ["stabilizer" if k else "self_dual_min_weight", f"cell_{q}_{n}_{k}"]
    assert l <= t and t + 1 == u == d and n - k == 2 * t and t >= 3
    if "shadow_index" in c:
        assert Q == q * q and c["shadow_index"] == 0 and c["multipliers"] == [1]
        assert c["margin"] == -mac_shadow0(q, n, k, d) and c["margin"] > 0
        return
    assert Q == q * q == n - (t - 1) and Q % 2 == 1 and 0 <= k <= n
    m, b, z = c["incidences"]
    assert m == n - (t - 2) and b == Q - 1 and z == Q**2 - 1 == m * b
    assert c["cuts"] == [[1, Q // 2], [-1, (-Q) // 2]]
    a, b_mult = c["multipliers"]
    assert a == b_mult == 1
    assert sum(x * y[0] for x, y in zip((a, b_mult), c["cuts"])) == 0
    assert sum(x * y[1] for x, y in zip((a, b_mult), c["cuts"])) == -c["margin"] == -1


def main() -> None:
    rows = list(csv.reader((D / "qudit_qec_updates_v1.csv").open()))[1:]
    certs = json.loads((D / "dual_v1.json").read_text())["certificates"]
    assert len(certs) == len(rows) == len({tuple(c["cell"]) for c in certs}) == 81
    rejected = 0
    for c, r in zip(certs, rows):
        check_cert(c, r)
        mac_shadow0(*c["cell"])
        paths = (
            [("cell", i) for i in range(4)]
            + [
                ("strength",),
                ("alphabet",),
                (("incidences", 1) if "incidences" in c else ("shadow_index",)),
                ("multipliers", 0),
                (("cuts", 1, 1) if "cuts" in c else ("cell", 2)),
                ("margin",),
            ]
        )
        for path in paths:
            bad = copy.deepcopy(c)
            obj = bad
            for idx in path[:-1]:
                obj = obj[idx]
            obj[path[-1]] += 1
            try:
                check_cert(bad, r)
            except (AssertionError, KeyError):
                rejected += 1
            else:
                raise ValueError(f"Mutation survived: {c['cell']} {path}")
    closed = sum(int(r[3]) == int(r[5]) for r in rows)
    print(f"checked={len(rows)} closed={closed} mutations_rejected={rejected}")
    print(dict(collections.Counter((int(r[0]), r[6]) for r in rows)))


if __name__ == "__main__":
    main()
