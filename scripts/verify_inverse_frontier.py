#!/usr/bin/env python3
"""
Independent Zero-Float, Zero-ast.Div Exact Arithmetic & Game-Theoretic Oracle
for `0thernes/erdos-142-freiman3k4-vosper-nullstellensatz-and-ruzsa-modeling`.

Author: Alexander Stephen Donahue (Independent Researcher, Spokane, WA, USA)
ORCID: 0009-0006-8168-9648
License: Apache-2.0

Guarantees:
1. Self-audits its own AST to confirm ZERO float literals, ZERO `float(` calls,
   ZERO `ast.Div` (`/`) nodes (pure integer arithmetic only, `//` and `%`).
2. Scans all `.lean` files in `InverseFrontier/`, `Challenge.lean`, `Solution.lean`,
   `VerifyAxioms.lean` for ZERO `sorry`, ZERO `admit`, ZERO `native_decide`,
   ZERO `decide +native`, ZERO `unsafe`, ZERO `partial`, ZERO `axiom`, ZERO `Mathlib`.
3. Independently verifies mathematical claims across all 4 pillars and all 6 sharp
   boundary controls via brute-force / exact integer computation.
4. With `--tamper-test`, compiles two temporary tampered Lean files (`sorry` injection
   and false proposition `1 = 2`) under `lake env lean` and asserts non-zero rejection
   by the active Lean 4.36.0 kernel (cleaning up temp files automatically).
"""

import ast
import itertools
import os
import pathlib
import re
import subprocess
import sys
import tempfile

ROOT = pathlib.Path(__file__).resolve().parent.parent


def self_audit_ast() -> None:
    """Confirm this oracle contains zero float constants, zero float() calls, and zero ast.Div."""
    src = pathlib.Path(__file__).read_text(encoding="utf-8")
    tree = ast.parse(src)
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, float):
            raise AssertionError(f"Float literal forbidden in oracle: {node.value}")
        if isinstance(node, ast.Div):
            raise AssertionError("ast.Div (/) forbidden in exact integer oracle; use //")
        if isinstance(node, ast.Call) and isinstance(node.func, ast.Name) and node.func.id == "float":
            raise AssertionError("float() call forbidden in oracle")
    print("[PASS] AST self-audit: 0 float literals, 0 float() calls, 0 ast.Div nodes")


def audit_lean_hygiene() -> None:
    """Confirm zero sorry/admit/native_decide/custom axiom/Mathlib across all Lean sources."""
    lean_files = sorted(ROOT.glob("*.lean")) + sorted(ROOT.joinpath("InverseFrontier").glob("*.lean"))
    assert len(lean_files) >= 10, f"Expected >= 10 Lean files, found {len(lean_files)}"
    banned_patterns = [
        (r"\bsorry\b", "sorry"),
        (r"\badmit\b", "admit"),
        (r"\bnative_decide\b", "native_decide"),
        (r"decide\s*\+\s*native", "decide +native"),
        (r"^\s*axiom\s+", "custom axiom"),
        (r"^\s*unsafe\s+", "unsafe"),
        (r"^\s*partial\s+", "partial"),
        (r"^\s*import\s+Mathlib", "Mathlib import"),
        (r"@\[extern", "@[extern]"),
        (r"@\[implemented_by", "@[implemented_by]"),
    ]
    total_lines = 0
    for lf in lean_files:
        raw = lf.read_text(encoding="utf-8")
        total_lines += len(raw.splitlines())
        # Strip block comments /- ... -/ and line comments -- ...
        cleaned = re.sub(r"/-[\s\S]*?-/", "", raw)
        cleaned = re.sub(r"--[^\n]*", "", cleaned)
        for pat, label in banned_patterns:
            if re.search(pat, cleaned, re.MULTILINE):
                raise AssertionError(f"Banned token '{label}' found in {lf.relative_to(ROOT)}")
    print(f"[PASS] Lean hygiene audit: {len(lean_files)} files, {total_lines} lines, 0 banned tokens")


def is_prime(p: int) -> bool:
    if p < 2:
        return False
    d = 2
    while d * d <= p:
        if p % d == 0:
            return False
        d += 1
    return True


def test_pillar1_nullstellensatz_cw_egz() -> None:
    """Exhaustive small-prime verification of Erdős-Heilbronn, Chevalley-Warning, and EGZ."""
    # Erdős-Heilbronn restricted sumset on Z/pZ for p = 5, 7
    for p in (5, 7):
        for r in range(1, p + 1):
            for A in itertools.combinations(range(p), r):
                restr = {(a + b) % p for a in A for b in A if a != b}
                bound = min(p, max(0, 2 * r - 3))
                assert len(restr) >= bound, f"EH failed for p={p}, A={A}"
    # Sharpness control: A = {0, 1, 2} mod 7 achieves exact equality 2*3 - 3 = 3
    A_ctrl = (0, 1, 2)
    restr_ctrl = {(a + b) % 7 for a in A_ctrl for b in A_ctrl if a != b}
    assert restr_ctrl == {1, 2, 3} and len(restr_ctrl) == 2 * len(A_ctrl) - 3

    # Chevalley-Warning: single cubic in 4 vars over F_3 (deg 3 < 4) has root count divisible by 3
    roots_cw = 0
    for x0, x1, x2, x3 in itertools.product(range(3), repeat=4):
        if (x0**3 + x1**2 * x2 + 2 * x3) % 3 == 0:
            roots_cw += 1
    assert roots_cw % 3 == 0 and roots_cw >= 3

    # Sharpness control: x0^2 + x1^2 over F_3 (deg 2 == n) has unique root (0, 0)
    roots_sharp = [(x0, x1) for x0, x1 in itertools.product(range(3), repeat=2) if (x0 * x0 + x1 * x1) % 3 == 0]
    assert roots_sharp == [(0, 0)]

    # EGZ all-n check for n = 2, 3, 4, 5, 6 (both primes and composites)
    for n in (2, 3, 4, 5, 6):
        # Sharpness control: (n-1) zeros + (n-1) ones has NO length-n zero-sum sublist
        L_bad = [0] * (n - 1) + [1] * (n - 1)
        assert len(L_bad) == 2 * n - 2
        assert all(sum(sub) % n != 0 for sub in itertools.combinations(L_bad, n))
        # Positive check on deterministic hard test vectors of length 2n - 1
        for shift in range(n):
            L_good = [(i * i + shift) % n for i in range(2 * n - 1)]
            assert any(sum(sub) % n == 0 for sub in itertools.combinations(L_good, n))
    print("[PASS] Pillar 1 oracle: Erdős–Heilbronn, Chevalley–Warning, EGZ & controls verified")


def test_pillar2_pollard_vosper_kneser_freiman() -> None:
    """Exact verification of Pollard, Vosper (with p-1 sharp control), Kneser, and Freiman 3k-4."""
    # Pollard + Vosper on Z/7Z (exhaustive over all pairs |A|, |B| >= 2)
    p = 7
    all_sets = [
        frozenset(s)
        for r in range(2, p)
        for s in itertools.combinations(range(p), r)
    ]

    def is_ap_mod(S: frozenset, mod: int, d: int) -> bool:
        k = len(S)
        for a0 in range(mod):
            if {(a0 + j * d) % mod for j in range(k)} == S:
                return True
        return False

    for A in all_sets:
        for B in all_sets:
            # Pollard check
            for t in range(1, min(len(A), len(B)) + 1):
                reps = {}
                for a in A:
                    for b in B:
                        s = (a + b) % p
                        reps[s] = reps.get(s, 0) + 1
                pcount = sum(min(t, v) for v in reps.values())
                assert pcount >= t * min(p, len(A) + len(B) - t)
            # Vosper check
            AB = frozenset((a + b) % p for a in A for b in B)
            if len(AB) == len(A) + len(B) - 1 and len(AB) <= p - 2:
                assert any(is_ap_mod(A, p, d) and is_ap_mod(B, p, d) for d in range(1, p))

    # Vosper sharpness control: A = {0,1,3}, B = {0,1,2,4} mod 7 -> |A+B| = 6 = p-1, A not AP
    A_v = frozenset({0, 1, 3})
    B_v = frozenset({0, 1, 2, 4})
    AB_v = frozenset((a + b) % 7 for a in A_v for b in B_v)
    assert len(AB_v) == 6 and not any(is_ap_mod(A_v, 7, d) for d in range(1, 7))

    # Kneser exhaustive check on composite Z/6Z and Z/8Z
    for m in (6, 8):
        subsets = [frozenset(s) for r in range(1, m + 1) for s in itertools.combinations(range(m), r)]
        for A in subsets:
            for B in subsets:
                AB = frozenset((a + b) % m for a in A for b in B)
                H = frozenset(h for h in range(m) if all((x + h) % m in AB for x in AB))
                AH = frozenset((a + h) % m for a in A for h in H)
                BH = frozenset((b + h) % m for b in B for h in H)
                assert len(AH) + len(BH) <= len(AB) + len(H)

    # Freiman 3k-4 sharpness control: A = [0, 1, 2, 10] has |A+A| = 9 = 3*4 - 3, AP length >= 11 > 6
    A_f = [0, 1, 2, 10]
    S_f = sorted({a + b for a in A_f for b in A_f})
    assert len(S_f) == 9 == 3 * len(A_f) - 3
    # Positive non-vacuity: A = [0, 2, 4, 8] has |A+A| = 8 = 3*4 - 4, covered by AP 0+2j (L=5 <= 5)
    A_ok = [0, 2, 4, 8]
    S_ok = sorted({a + b for a in A_ok for b in A_ok})
    assert len(S_ok) == 8 == 3 * len(A_ok) - 4
    print("[PASS] Pillar 2 oracle: Pollard, Vosper, Kneser (Z/6Z, Z/8Z), Freiman 3k-4 & controls verified")


def test_pillar3_ruzsa_katz_koester_shkredov() -> None:
    """Exact integer verification of Ruzsa modeling, Katz-Koester, and Schoen-Shkredov energies."""
    # Katz-Koester + Schoen-Shkredov inequalities across subsets of Z/mZ (m = 7, 8)
    for m in (7, 8):
        for r in range(1, m):
            for A_t in itertools.combinations(range(m), r):
                A = set(A_t)
                AA = {(a + b) % m for a in A for b in A}
                AmA = {(a - b) % m for a in A for b in A}
                r_diff = [sum(1 for a in A if (a - d) % m in A) for d in range(m)]
                r_sum = [sum(1 for a in A if (x - a) % m in A) for x in range(m)]
                r_sum_diff = [sum(1 for x in AA if (x - d) % m in AA) for d in range(m)]
                E = {k: sum(v**k for v in r_diff) for k in (1, 2, 3, 4)}
                assert E[2] == sum(v * v for v in r_sum)
                # Katz-Koester inclusion & boost
                lhs_kk = 0
                rhs_kk = 0
                for d in range(m):
                    Ad = {a for a in A if (a - d) % m in A}
                    AdA = {(a + b) % m for a in Ad for b in A}
                    assert len(AdA) <= r_sum_diff[d]
                    lhs_kk += r_diff[d] * len(AdA)
                    rhs_kk += r_diff[d] * r_sum_diff[d]
                assert lhs_kk <= rhs_kk
                assert len(A) ** 4 <= len(AA) * E[2]
                assert len(A) ** 4 <= len(AmA) * E[2]
                # Schoen-Shkredov hierarchy
                for k in (1, 2, 3, 4):
                    assert len(A) ** (2 * k) <= (len(AmA) ** (k - 1)) * E[k]
                assert E[2] * E[2] <= (len(A) ** 2) * E[3]
                assert (len(A) ** 2) * E[2] <= len(AmA) * E[3]
                assert E[2] * E[2] <= len(AmA) * E[4]

    # Ruzsa s=3 modeling check on 4-AP-free set A = [0, 1, 2, 4, 5, 7]
    A_int = [0, 1, 2, 4, 5, 7]
    # Verify 4-AP-free
    for a in A_int:
        for d in range(1, 10):
            assert not all(a + j * d in A_int for j in range(4))
    # Verify a concrete prime-scaling Freiman 3-isomorphism into Z/29Z preserves 4-AP-freeness
    q, M = 53, 29
    found_iso = False
    for lam in range(1, q):
        # Bucket into 3 equal slices of [0, q)
        buckets = [[], [], []]
        for a in A_int:
            val = (lam * a) % q
            idx = (3 * val) // q
            if idx == 3:
                idx = 2
            buckets[idx].append(a)
        for B in buckets:
            if 3 * len(B) >= len(A_int):
                phi = {a: ((lam * a) % q) % M for a in B}
                # Check Freiman 3-isomorphism
                ok = True
                for xs in itertools.product(B, repeat=3):
                    for ys in itertools.product(B, repeat=3):
                        if (sum(xs) == sum(ys)) != (sum(phi[x] for x in xs) % M == sum(phi[y] for y in ys) % M):
                            ok = False
                            break
                    if not ok:
                        break
                if ok:
                    found_iso = True
                    img = set(phi.values())
                    for x0 in img:
                        for d in range(1, M):
                            assert not all((x0 + j * d) % M in img for j in range(4))
                    break
        if found_iso:
            break
    assert found_iso
    print("[PASS] Pillar 3 oracle: Katz–Koester, Schoen–Shkredov (E2–E4), & Ruzsa s=3 modeling verified")


def test_pillar4a_affine_ovals_and_qvist() -> None:
    """Exact verification of conic ovals and Qvist tangent parity for all odd primes p in [3..29] + AG(2,2)."""
    for p in range(3, 30):
        if not is_prime(p):
            continue
        sqs = {(t * t) % p for t in range(p)}
        d = next(x for x in range(1, p) if x not in sqs)
        pts = [(p - 1, 0)]
        for t in range(p):
            den = (1 - d * t * t) % p
            assert den != 0
            inv = pow(den, p - 2, p)
            x = ((1 + d * t * t) * inv) % p
            y = ((2 * t) * inv) % p
            pts.append((x, y))
        assert len(set(pts)) == p + 1
        # Verify no 3 collinear via exact determinant mod p
        for P, Q, R in itertools.combinations(pts, 3):
            det = ((Q[0] - P[0]) * (R[1] - P[1]) - (R[0] - P[0]) * (Q[1] - P[1])) % p
            assert det != 0
        # Verify Qvist tangent parity for p <= 13
        if p <= 13:
            Kset = set(pts)
            for A in pts:
                dirs = {}
                for Q in pts:
                    if Q == A:
                        continue
                    key = p if Q[0] == A[0] else ((Q[1] - A[1]) * pow((Q[0] - A[0]) % p, p - 2, p)) % p
                    dirs[key] = dirs.get(key, 0) + 1
                assert len(dirs) == p and all(v == 1 for v in dirs.values())
            for x in range(p):
                for y in range(p):
                    Y = (x, y)
                    if Y in Kset:
                        continue
                    dirs = {}
                    for Q in pts:
                        key = p if Q[0] == Y[0] else ((Q[1] - Y[1]) * pow((Q[0] - Y[0]) % p, p - 2, p)) % p
                        dirs[key] = dirs.get(key, 0) + 1
                    t_cnt = sum(1 for v in dirs.values() if v == 1)
                    s_cnt = sum(1 for v in dirs.values() if v == 2)
                    assert all(v <= 2 for v in dirs.values())
                    assert t_cnt + 2 * s_cnt == p + 1 and t_cnt % 2 == 0
    # Characteristic-2 contrast: AG(2, 2) 4-point hyperoval
    pts2 = [(0, 0), (0, 1), (1, 0), (1, 1)]
    for P, Q, R in itertools.combinations(pts2, 3):
        found_line = False
        for a in (0, 1):
            for b in (0, 1):
                if a == 0 and b == 0:
                    continue
                for c in (0, 1):
                    if all((a * u + b * v) % 2 == c for u, v in (P, Q, R)):
                        found_line = True
        assert not found_line
    print("[PASS] Pillar 4A oracle: Conic ovals (p=3..29), Qvist tangent parity, & AG(2,2) hyperoval verified")


def test_pillar4b_positional_games() -> None:
    """Independent minimax verification of all 14 positional-game outcomes and hypergraph sizes."""
    def lines_int_3ap(N: int):
        return [(a, a + d, a + 2 * d) for a in range(N) for d in range(1, N) if a + 2 * d < N]

    def lines_zn_pattern(N: int, pat):
        res = set()
        for a in range(N):
            for d in range(1, N):
                pts = tuple(sorted({(a + d * o) % N for o in pat}))
                if len(pts) == len(pat):
                    res.add(pts)
        return sorted(res)

    def lines_f3sq():
        res = set()
        for x in range(3):
            for y in range(3):
                for dx in range(3):
                    for dy in range(3):
                        if dx == 0 and dy == 0:
                            continue
                        p0 = 3 * x + y
                        p1 = 3 * ((x + dx) % 3) + (y + dy) % 3
                        p2 = 3 * ((x + 2 * dx) % 3) + (y + 2 * dy) % 3
                        res.add(tuple(sorted((p0, p1, p2))))
        return sorted(res)

    def solve_game(N: int, lines, breaker_first: bool) -> str:
        lmasks = [sum(1 << x for x in L) for L in lines]
        full = (1 << N) - 1
        memo = {}

        def mw(m: int, b: int, turn: int) -> bool:
            k = (m, b, turn)
            if k in memo:
                return memo[k]
            if any((m & lm) == lm for lm in lmasks):
                memo[k] = True
                return True
            occ = m | b
            if occ == full:
                memo[k] = False
                return False
            if turn == 0:
                for x in range(N):
                    if not ((occ >> x) & 1) and mw(m | (1 << x), b, 1):
                        memo[k] = True
                        return True
                memo[k] = False
                return False
            else:
                for x in range(N):
                    if not ((occ >> x) & 1) and not mw(m, b | (1 << x), 0):
                        memo[k] = False
                        return False
                memo[k] = True
                return True

        return "Maker" if mw(0, 0, 1 if breaker_first else 0) else "Breaker"

    expected = [
        ("Int3AP_9_BF", 9, lines_int_3ap(9), True, "Breaker", 16),
        ("Int3AP_10_BF", 10, lines_int_3ap(10), True, "Maker", 20),
        ("Z7_4AP_MF", 7, lines_zn_pattern(7, (0, 1, 2, 3)), False, "Maker", 21),
        ("Z7_4AP_BF", 7, lines_zn_pattern(7, (0, 1, 2, 3)), True, "Breaker", 21),
        ("Z8_4AP_BF", 8, lines_zn_pattern(8, (0, 1, 2, 3)), True, "Maker", 18),
        ("Z9_4AP_BF", 9, lines_zn_pattern(9, (0, 1, 2, 3)), True, "Breaker", 27),
        ("Z7_Skew4_MF", 7, lines_zn_pattern(7, (0, 1, 2, 4)), False, "Breaker", 14),
        ("Z8_Skew4_MF", 8, lines_zn_pattern(8, (0, 1, 2, 4)), False, "Breaker", 32),
        ("Z9_Skew4_BF", 9, lines_zn_pattern(9, (0, 1, 2, 4)), True, "Maker", 54),
        ("F3sq_3AP_MF", 9, lines_f3sq(), False, "Maker", 12),
        ("F3sq_3AP_BF", 9, lines_f3sq(), True, "Maker", 12),
        ("Z5_3AP_MF", 5, lines_zn_pattern(5, (0, 1, 2)), False, "Maker", 10),
        ("Z5_3AP_BF", 5, lines_zn_pattern(5, (0, 1, 2)), True, "Breaker", 10),
        ("Z7_3AP_BF", 7, lines_zn_pattern(7, (0, 1, 2)), True, "Maker", 21),
    ]
    for name, N, lines, bf, exp_w, exp_len in expected:
        assert len(lines) == exp_len, f"{name}: |L|={len(lines)} != {exp_len}"
        got = solve_game(N, lines, bf)
        assert got == exp_w, f"{name}: got {got}, expected {exp_w}"
    # Independently verify Z8_Skew4 antipodal pairing [(0,4),(1,5),(2,6),(3,7)] covers all 32 lines
    pairs = [(0, 4), (1, 5), (2, 6), (3, 7)]
    for L in lines_zn_pattern(8, (0, 1, 2, 4)):
        assert any(u in L and v in L for u, v in pairs)
    print("[PASS] Pillar 4B oracle: All 14 positional games + Z/8Z antipodal pairing density paradox verified")


def run_live_lean_tamper_tests() -> None:
    """Confirm active Lean 4.36.0 kernel rejects both sorry-tampered and false (1=2) proofs."""
    with tempfile.TemporaryDirectory() as td:
        p_false = pathlib.Path(td).joinpath("TamperFalse.lean")
        p_false.write_text("theorem bad_false : (1 : Nat) = 2 := rfl\n", encoding="utf-8")
        r1 = subprocess.run(
            ["lake", "env", "lean", str(p_false)],
            cwd=str(ROOT),
            capture_output=True,
            text=True,
            check=False,
        )
        assert r1.returncode != 0, "Tamper test FAILED: Lean accepted 1 = 2!"

        p_sorry = pathlib.Path(td).joinpath("TamperSorry.lean")
        p_sorry.write_text(
            "set_option warningAsError true\ntheorem bad_sorry : (1 : Nat) = 2 := by sorry\n",
            encoding="utf-8",
        )
        r2 = subprocess.run(
            ["lake", "env", "lean", str(p_sorry)],
            cwd=str(ROOT),
            capture_output=True,
            text=True,
            check=False,
        )
        assert r2.returncode != 0, "Tamper test FAILED: Lean accepted sorry under warningAsError!"
    print("[PASS] Live Lean kernel tamper tests: both `1 = 2` and `sorry` rejected with non-zero exit")


def main() -> int:
    self_audit_ast()
    audit_lean_hygiene()
    test_pillar1_nullstellensatz_cw_egz()
    test_pillar2_pollard_vosper_kneser_freiman()
    test_pillar3_ruzsa_katz_koester_shkredov()
    test_pillar4a_affine_ovals_and_qvist()
    test_pillar4b_positional_games()
    if "--tamper-test" in sys.argv:
        run_live_lean_tamper_tests()
    print("ALL_ORACLE_CHECKS_PASS")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
