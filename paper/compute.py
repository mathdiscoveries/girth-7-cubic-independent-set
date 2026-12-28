#!/usr/bin/env python3
"""Deterministic verification script for girth-7-cubic-independent-set. It uses
no binary floats: counts and rational bounds are exact integers and Fractions,
and decimal values come from 60-digit Decimal arithmetic (with ln and exp).

Scope note: independently recomputes exact witness counts, structural counts,
rational atanh logarithm enclosures, and the 14-interval rational certificate
assembly; per-orbit LP and Bernstein polynomial feasibility across all 5,195
orbits is certified directly inside the pure-kernel Lean 4 library.

Independently recomputes and checks:
1. Exact independent-set counts and independence polynomials for:
   - the 14-vertex Heawood (3, 6)-cage H_{3,6} (i = 458),
   - the 30-vertex Tutte-Coxeter (3, 8)-cage H_{3,8} (i = 476,187), via BOTH
     the 10-vertex independent cut S = {3k} (five disjoint P_4 paths, 1,024
     subsets) AND direct exact vertex-branching inclusion-exclusion.
2. Exact combinatorics of the depth-2 and depth-3 local-view LPs:
   - 10 depth-2 branch triples, 56 depth-3 girth-8 branch triples,
   - |Aut(T_3)| = 3,072 and 48 cross-branch leaf pairs.
3. Exact rational verification of the pure-kernel Lean 4 certificate sums:
   - self-contained depth-2 head bound on [0, 1/32] (d2HeadU / d2Scale),
   - exact two-sided atanh rational logarithm enclosures (logDivLoRat,
     logDivHiRat) and fhLowerRat <= (1/30) log 476,187,
   - all 13 subinterval rational upper bounds on [1/32, 1] for both
     Theorem 2 (girth >= 7, g7Certs) and Theorem 3 (girth >= 8, g8Certs),
   - exact verification of both Lean target residuals
     delta_7 <= 0.000008586237239455637230 and
     delta_8 <= 0.000008404413609419833539,
   - gap closure vs Perarnau-Perkins (2018) Corollary 6 (Heawood bound) and
     growth-rate ceilings i(G)^(1/n), in 60-digit Decimal arithmetic, rounded up.
"""

# Standard Library
from decimal import Decimal, ROUND_CEILING, ROUND_FLOOR, ROUND_HALF_EVEN, getcontext
from fractions import Fraction
import itertools
import math
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from ouropen_emit import Emitter

getcontext().prec = 60

# Exact adjacency lists of the Tutte-Coxeter (3, 8)-cage (matching Witness.lean)
TC_ADJ = [
    (1, 17, 29), (0, 2, 22), (1, 3, 9), (2, 4, 26), (3, 5, 13),
    (4, 6, 18), (5, 7, 23), (6, 8, 28), (7, 9, 15), (2, 8, 10),
    (9, 11, 19), (10, 12, 24), (11, 13, 29), (4, 12, 14), (13, 15, 21),
    (8, 14, 16), (15, 17, 25), (0, 16, 18), (5, 17, 19), (10, 18, 20),
    (19, 21, 27), (14, 20, 22), (1, 21, 23), (6, 22, 24), (11, 23, 25),
    (16, 24, 26), (3, 25, 27), (20, 26, 28), (7, 27, 29), (0, 12, 28),
]

# Exact adjacency list of the Heawood (3, 6)-cage (LCF [5, -5]^7)
HEAWOOD_ADJ = [
    ((v - 1) % 14, (v + 1) % 14, (v + (5 if v % 2 == 0 else -5)) % 14)
    for v in range(14)
]

# Exact depth-2 head polynomial u(t) / d2Scale from Depth2Head.lean
D2_SCALE = 1000000000000
D2_HEAD_U = [
    0, 1000000000000, -3999998891261, 18999913802904, -97975508103212,
    527847549548164, -2759532065449208, 10289931989408600,
]

# Exact 13 interval certificate u-polynomials from Girth7Cert.lean (D = 10^10)
G7_CERTS = [
    (1, 2, 32, 10**10, [327578, 9962018848, -38188249088, 144487677952, -335260155904]),
    (2, 3, 32, 10**10, [2643419, 9818569440, -34765992960, 107209031680, -179009748992]),
    (3, 4, 32, 10**10, [9070894, 9550870368, -30532930560, 77072367616, -97488207872]),
    (2, 3, 16, 10**10, [23156695, 9130832192, -25810592256, 53348163584, -52552335360]),
    (3, 4, 16, 10**10, [57507237, 8394635792, -19861358080, 31861960704, -23289987072]),
    (4, 5, 16, 10**10, [101285597, 7685995296, -15573444608, 20367118336, -11772362752]),
    (5, 6, 16, 10**10, [161728209, 6934163264, -12080930304, 13196656640, -6292570112]),
    (6, 7, 16, 10**10, [225191406, 6286548368, -9608439040, 9015394304, -3653304320]),
    (7, 8, 16, 10**10, [287085314, 5744332864, -7831686656, 6436564992, -2255945728]),
    (4, 5, 8, 10**10, [533375208, 3984028992, -3121185408, 847109120, 223285248]),
    (5, 6, 8, 10**10, [776670540, 2731272880, -827553152, -850805760, 605040640]),
    (6, 7, 8, 10**10, [1056229952, 1586098976, 777383808, -1669760512, 674672640]),
    (7, 8, 8, 10**10, [1318403134, 755184072, 1572417088, -1794230272, 571559936]),
]

# Exact 13 interval certificate u-polynomials from Girth8Cert.lean (D = 10^9)
G8_CERTS = [
    (1, 2, 32, 10**9, [32514, 996209056, -3818533888, 14436532224, -33418117120]),
    (2, 3, 32, 10**9, [263230, 981889472, -3476730880, 10717724672, -17877172224]),
    (3, 4, 32, 10**9, [918322, 954738048, -3049367552, 7688585216, -9718202368]),
    (2, 3, 16, 10**9, [2316683, 913062992, -2580920320, 5334454272, -5255004160]),
    (3, 4, 16, 10**9, [5823202, 838198784, -1977915648, 3162624000, -2303852544]),
    (4, 5, 16, 10**9, [10299252, 766210560, -1544874496, 2007949312, -1152516096]),
    (5, 6, 16, 10**9, [15422242, 699964848, -1226978560, 1337286656, -628162560]),
    (6, 7, 16, 10**9, [20823138, 641354352, -992770048, 929124352, -366936064]),
    (7, 8, 16, 10**9, [30277653, 564085680, -759866368, 624533504, -222887936]),
    (4, 5, 8, 10**9, [41302597, 485599336, -548831104, 370047488, -106520576]),
    (5, 6, 8, 10**9, [73408812, 298375880, -138855872, -29721088, 40034304]),
    (6, 7, 8, 10**9, [103214599, 170930848, 54132224, -146899456, 61071360]),
    (7, 8, 8, 10**9, [136948991, 54139072, 190774336, -202784256, 63254528]),
]


def graph_girth(adj):
    """Exact girth via BFS from every vertex."""
    n = len(adj)
    best = n + 1
    for s in range(n):
        dist = [-1] * n
        parent = [-1] * n
        dist[s] = 0
        q = [s]
        head = 0
        while head < len(q):
            u = q[head]
            head += 1
            for v in adj[u]:
                if dist[v] == -1:
                    dist[v] = dist[u] + 1
                    parent[v] = u
                    q.append(v)
                elif parent[u] != v:
                    best = min(best, dist[u] + dist[v] + 1)
    return best


def indep_poly_exact(adj):
    """Exact independence polynomial P_G(t) = sum_k i_k t^k via branch-and-bound."""
    n = len(adj)
    masks = [0] * n
    for u, nbrs in enumerate(adj):
        m = 0
        for v in nbrs:
            m |= 1 << v
        masks[u] = m

    memo = {}

    def solve(rem):
        if rem == 0:
            return (1,)
        if rem in memo:
            return memo[rem]
        # Pick vertex of maximum degree inside rem
        best_v = -1
        best_d = -1
        tmp = rem
        while tmp:
            lsb = tmp & -tmp
            v = lsb.bit_length() - 1
            d = (masks[v] & rem).bit_count()
            if d > best_d:
                best_d = d
                best_v = v
            tmp ^= lsb
        if best_d == 0:
            k = rem.bit_count()
            res = tuple(math.comb(k, j) for j in range(k + 1))
            memo[rem] = res
            return res
        rem_no_v = rem ^ (1 << best_v)
        p_out = solve(rem_no_v)
        p_in = solve(rem_no_v & ~masks[best_v])
        deg = max(len(p_out) - 1, len(p_in))
        out = [0] * (deg + 1)
        for i, c in enumerate(p_out):
            out[i] += c
        for i, c in enumerate(p_in):
            out[i + 1] += c
        res = tuple(out)
        memo[rem] = res
        return res

    return solve((1 << n) - 1)


def tc_cut_count():
    """Reproduce TutteCoxeterCount.lean's 10-vertex independent cut S = {3k}."""
    cut = [3 * k for k in range(10)]
    cut_set = set(cut)
    # Verify S is independent
    for u in cut:
        for v in TC_ADJ[u]:
            if v in cut_set:
                raise AssertionError('cut is not independent')
    paths = [
        [2, 1, 22, 23],
        [5, 4, 13, 14],
        [8, 7, 28, 29],
        [11, 10, 19, 20],
        [17, 16, 25, 26],
    ]
    # Verify partition and path structure
    seen = set(cut)
    for p in paths:
        for idx, v in enumerate(p):
            assert v not in seen
            seen.add(v)
            for nb in TC_ADJ[v]:
                if nb not in cut_set:
                    assert nb in p and abs(p.index(nb) - idx) == 1
    assert len(seen) == 30

    # Precompute bitmasks
    cut_idx = {v: k for k, v in enumerate(cut)}
    p_masks = []
    for p in paths:
        ms = []
        for v in p:
            m = 0
            for nb in TC_ADJ[v]:
                if nb in cut_idx:
                    m |= 1 << cut_idx[nb]
            ms.append(m)
        p_masks.append(ms)

    def p4_count(f0, f1, f2, f3):
        n0 = 1 + (1 if f0 else 0)
        t0 = 1 if f1 else 0
        n1 = n0 + t0
        t1 = n0 if f2 else 0
        n2 = n1 + t1
        t2 = n1 if f3 else 0
        return n2 + t2

    total = 0
    for mask in range(1 << 10):
        prod = 1
        for ms in p_masks:
            prod *= p4_count(
                (mask & ms[0]) == 0,
                (mask & ms[1]) == 0,
                (mask & ms[2]) == 0,
                (mask & ms[3]) == 0,
            )
        total += prod
    return total


def atanh_rat(k_terms: int, y: Fraction) -> Fraction:
    s = Fraction(0)
    for m in range(k_terms):
        s += (y ** (2 * m + 1)) / (2 * m + 1)
    return 2 * s


def log_div_lo_rat(k_terms: int, p: int, q: int) -> Fraction:
    y = Fraction(p - q, p + q)
    return atanh_rat(k_terms, y)


def log_div_hi_rat(k_terms: int, p: int, q: int) -> Fraction:
    y = Fraction(p - q, p + q)
    return atanh_rat(k_terms, y) + (2 * (y ** (2 * k_terms + 1))) / (
        (2 * k_terms + 1) * (1 - y * y)
    )


def interval_upper_rat(cert) -> Fraction:
    a_num, b_num, q_den, d_scale, u = cert
    a = Fraction(a_num, q_den)
    b = Fraction(b_num, q_den)
    u0, u1, u2, u3, u4 = (Fraction(c, d_scale) for c in u)
    lb = (
        log_div_hi_rat(8, b_num, a_num)
        if u0 >= 0
        else log_div_lo_rat(8, b_num, a_num)
    )
    return (
        u0 * lb
        + u1 * (b - a)
        + u2 * (b * b - a * a) / 2
        + u3 * (b**3 - a**3) / 3
        + u4 * (b**4 - a**4) / 4
    )


def head_upper_rat() -> Fraction:
    s = Fraction(0)
    t = Fraction(1, 32)
    for p in range(7):
        s += Fraction(D2_HEAD_U[p + 1], D2_SCALE) * (t ** (p + 1)) / (p + 1)
    return s


def fh_lower_rat() -> Fraction:
    return (19 * log_div_lo_rat(10, 2, 1) - log_div_hi_rat(4, 524288, 476187)) / 30


def poly_eval_frac(coeffs, t: Fraction) -> Fraction:
    acc = Fraction(0)
    for c in reversed(coeffs):
        acc = acc * t + c
    return acc


def dec_from_frac(f: Fraction) -> Decimal:
    return Decimal(f.numerator) / Decimal(f.denominator)


def fmt_dec(val: Decimal, places: int, rounding=ROUND_CEILING) -> str:
    q = Decimal(10) ** (-places)
    return str(val.quantize(q, rounding=rounding))


def main() -> None:
    em = Emitter(Path(__file__).resolve().parent / 'numbers.json')

    # 1. Exact witness counts & girths
    h_girth = graph_girth(HEAWOOD_ADJ)
    tc_girth = graph_girth(TC_ADJ)
    h_poly = indep_poly_exact(HEAWOOD_ADJ)
    tc_poly = indep_poly_exact(TC_ADJ)
    h_count = sum(h_poly)
    tc_count_bb = sum(tc_poly)
    tc_count_cut = tc_cut_count()

    em.check('heawood_regular_girth6', all(len(a) == 3 for a in HEAWOOD_ADJ) and h_girth == 6)
    em.check('heawood_indep_count', h_count == 458)
    em.check('tc_regular_girth8', all(len(a) == 3 for a in TC_ADJ) and tc_girth == 8)
    em.check('tc_indep_count_dual_method', tc_count_bb == 476187 and tc_count_cut == 476187)
    em.check('tc_alpha_15', len(tc_poly) - 1 == 15 and tc_poly[15] == 2)

    em.emit('heawood_count', h_count)
    em.emit('tc_count', tc_count_bb)
    em.emit('tc_cut_subsets', 1 << 10)

    # 2. Exact structural counts
    d2_views = sum(1 for a in range(3) for b in range(a, 3) for c in range(b, 3))
    d3_g8_triples = sum(1 for a in range(6) for b in range(a, 6) for c in range(b, 6))
    aut_t3_order = math.factorial(3) * (2**3) * (2**6)
    cross_pairs = math.comb(3, 2) * 4 * 4
    em.check('d2_views_10', d2_views == 10)
    em.check('d3_g8_triples_56', d3_g8_triples == 56)
    em.check('aut_t3_3072', aut_t3_order == 3072)
    em.check('cross_pairs_48', cross_pairs == 48)
    em.emit('d2_views', d2_views)
    em.emit('d3_g8_triples', d3_g8_triples)
    em.emit('aut_t3_order', aut_t3_order)
    em.emit('cross_pairs', cross_pairs)

    # 3. Exact rational head, fhLowerRat, and 13-interval sums
    head_r = head_upper_rat()
    fh_lo_r = fh_lower_rat()
    g7_ivs = [interval_upper_rat(c) for c in G7_CERTS]
    g8_ivs = [interval_upper_rat(c) for c in G8_CERTS]
    g7_tot = head_r + sum(g7_ivs)
    g8_tot = head_r + sum(g8_ivs)

    delta7_target = Fraction(8586237239455637230, 10**24)
    delta8_target = Fraction(8404413609419833539, 10**24)
    em.check('g7_exact_rational_bound', g7_tot <= fh_lo_r + delta7_target)
    em.check('g8_exact_rational_bound', g8_tot <= fh_lo_r + delta8_target)

    # 60-digit Decimal evaluations of log constants
    ln_h = Decimal(h_count).ln() / Decimal(14)
    ln_tc = Decimal(tc_count_bb).ln() / Decimal(30)
    em.check('fh_lower_sound', dec_from_frac(fh_lo_r) <= ln_tc)

    # Bounds above (1/30) ln(476187), in 60-digit Decimal arithmetic
    f7_upper = ln_tc + dec_from_frac(delta7_target)
    f8_upper = ln_tc + dec_from_frac(delta8_target)
    exp_h = ln_h.exp()
    exp_tc = ln_tc.exp()
    exp_g7_upper = f7_upper.exp()
    exp_g8_upper = f8_upper.exp()

    gap_heawood_tc = ln_h - ln_tc
    closed_g7_pct = (Decimal(1) - dec_from_frac(delta7_target) / gap_heawood_tc) * Decimal(100)
    closed_g8_pct = (Decimal(1) - dec_from_frac(delta8_target) / gap_heawood_tc) * Decimal(100)

    em.check('exp_g7_below_printed', exp_g7_upper < Decimal('1.5461904272'))
    em.check('exp_g8_below_printed', exp_g8_upper < Decimal('1.5461901461'))
    em.check('gap_closed_g7_gt_9953', closed_g7_pct > Decimal('99.53'))
    em.check('gap_closed_g8_gt_9954', closed_g8_pct > Decimal('99.54'))

    em.emit('f_heawood_10', fmt_dec(ln_h, 10, ROUND_FLOOR))
    em.emit('f_tc_10', fmt_dec(ln_tc, 10, ROUND_FLOOR))
    em.emit('f_g7_upper_10', fmt_dec(f7_upper, 10, ROUND_CEILING))
    em.emit('f_g8_upper_10', fmt_dec(f8_upper, 10, ROUND_CEILING))
    em.emit('exp_heawood_10', fmt_dec(exp_h, 10, ROUND_FLOOR))
    em.emit('exp_tc_10', fmt_dec(exp_tc, 10, ROUND_FLOOR))
    em.emit('exp_g7_upper_10', fmt_dec(exp_g7_upper, 10, ROUND_CEILING))
    em.emit('exp_g8_upper_10', fmt_dec(exp_g8_upper, 10, ROUND_CEILING))
    em.emit('gap_heawood_tc_6', fmt_dec(gap_heawood_tc, 6, ROUND_FLOOR))
    em.emit('gap_closed_g7_pct', fmt_dec(closed_g7_pct, 2, ROUND_FLOOR))
    em.emit('gap_closed_g8_pct', fmt_dec(closed_g8_pct, 2, ROUND_FLOOR))
    em.emit('head_upper_10', fmt_dec(dec_from_frac(head_r), 10, ROUND_CEILING))
    em.emit('eps_g7_u6', fmt_dec(dec_from_frac(delta7_target) * Decimal(10**6), 2, ROUND_CEILING))
    em.emit('eps_g8_u6', fmt_dec(dec_from_frac(delta8_target) * Decimal(10**6), 2, ROUND_CEILING))
    cert_g7_excess = dec_from_frac(g7_tot) - ln_tc
    cert_g8_excess = dec_from_frac(g8_tot) - ln_tc
    slack_g7 = dec_from_frac(delta7_target) - cert_g7_excess
    slack_g8 = dec_from_frac(delta8_target) - cert_g8_excess
    em.check('slack_g7_pos', slack_g7 > Decimal('0.60e-6'))
    em.check('slack_g8_pos', slack_g8 > Decimal('0.60e-6'))
    em.emit('cert_g7_u6', fmt_dec(cert_g7_excess * Decimal(10**6), 2, ROUND_CEILING))
    em.emit('cert_g8_u6', fmt_dec(cert_g8_excess * Decimal(10**6), 2, ROUND_CEILING))
    em.emit('slack_g7_u6', fmt_dec(slack_g7 * Decimal(10**6), 2, ROUND_FLOOR))
    em.emit('slack_g8_u6', fmt_dec(slack_g8 * Decimal(10**6), 2, ROUND_FLOOR))
    em.emit('d2_triples', str(3**3))
    em.emit('two_pow_19', f'{2**19:,}'.replace(',', '{,}'))
    eps7_1e24 = delta7_target * 10**24
    eps8_1e24 = delta8_target * 10**24
    em.check('eps_g7_exact_1e24', eps7_1e24.denominator == 1)
    em.check('eps_g8_exact_1e24', eps8_1e24.denominator == 1)
    em.emit('eps_g7_num', f'{eps7_1e24.numerator:,}'.replace(',', '{,}'))
    em.emit('eps_g8_num', f'{eps8_1e24.numerator:,}'.replace(',', '{,}'))

    # Compare per-interval Tutte-Coxeter free-energy increments vs certified bounds
    def tc_log_p(t: Fraction) -> Decimal:
        val = poly_eval_frac(tc_poly, t)
        return dec_from_frac(val).ln() / Decimal(30)

    # Table 1: 14-row partition ([0, 1/32] + 13 subintervals) comparing TC vs G8 vs G7
    tc_head = tc_log_p(Fraction(1, 32))
    rows = []
    rows.append(
        f'$[0, \\tfrac{{1}}{{32}}]$ & $7$ & '
        f'${fmt_dec(tc_head, 8, ROUND_FLOOR)}$ & '
        f'${fmt_dec(dec_from_frac(head_r), 8, ROUND_CEILING)}$ & '
        f'${fmt_dec(dec_from_frac(head_r), 8, ROUND_CEILING)}$ & '
        f'${fmt_dec((dec_from_frac(head_r) - tc_head) * Decimal(10**6), 2, ROUND_CEILING)}$ \\\\[1.5pt]'
    )
    sum_tc = tc_head
    tail_excess_g7 = Decimal(0)
    total_excess_g7 = dec_from_frac(head_r) - tc_head
    for idx in range(13):
        a_n, b_n, q_d, _, _ = G7_CERTS[idx]
        a_f, b_f = Fraction(a_n, q_d), Fraction(b_n, q_d)
        tc_inc = tc_log_p(b_f) - tc_log_p(a_f)
        sum_tc += tc_inc
        g8_inc = dec_from_frac(g8_ivs[idx])
        g7_inc = dec_from_frac(g7_ivs[idx])
        em.check(f'iv_{idx}_g8_ge_tc', g8_inc >= tc_inc)
        em.check(f'iv_{idx}_g7_ge_tc', g7_inc >= tc_inc)
        total_excess_g7 += (g7_inc - tc_inc)
        if a_f >= Fraction(1, 2):
            tail_excess_g7 += (g7_inc - tc_inc)
        a_str = f'\\tfrac{{{a_f.numerator}}}{{{a_f.denominator}}}' if a_f.denominator != 1 else str(a_f.numerator)
        b_str = f'\\tfrac{{{b_f.numerator}}}{{{b_f.denominator}}}' if b_f.denominator != 1 else str(b_f.numerator)
        excess_g7 = (g7_inc - tc_inc) * Decimal(10**6)
        rows.append(
            f'$[{a_str}, {b_str}]$ & $4$ & '
            f'${fmt_dec(tc_inc, 8, ROUND_FLOOR)}$ & '
            f'${fmt_dec(g8_inc, 8, ROUND_CEILING)}$ & '
            f'${fmt_dec(g7_inc, 8, ROUND_CEILING)}$ & '
            f'${fmt_dec(excess_g7, 2, ROUND_CEILING)}$ \\\\[1.5pt]'
        )
    tail_share_pct = (tail_excess_g7 / total_excess_g7) * Decimal(100)
    em.check('tail_share_gt_93', tail_share_pct > Decimal(93))
    em.emit('tail_share_pct', fmt_dec(tail_share_pct, 0, ROUND_FLOOR))
    em.check('tc_telescope_exact', abs(sum_tc - ln_tc) < Decimal('1e-50'))
    em.emit_table('tab_intervals', '\n'.join(rows))

    # Table 2: Comparison across extremal cubic girth benchmarks
    tc_count_tex = f'{tc_count_bb:,}'.replace(',', '{,}')
    bench_rows = [
        f'Heawood $(3,6)$-cage $H_{{3,6}}$ ($g \\ge 5$, \\cite{{perarnau2018}}) & $14$ & ${h_count}$ & ${fmt_dec(ln_h, 8, ROUND_FLOOR)}$ & ${fmt_dec(exp_h, 8, ROUND_FLOOR)}$ & $+{fmt_dec(gap_heawood_tc * Decimal(10**6), 2, ROUND_HALF_EVEN)}$ \\\\',
        f'Theorem~\\ref{{thm:girth7}} ($g \\ge 7$, Lean~4) & all $n$ & --- & $\\le {fmt_dec(f7_upper, 8, ROUND_CEILING)}$ & $\\le {fmt_dec(exp_g7_upper, 8, ROUND_CEILING)}$ & $\\le +{fmt_dec(dec_from_frac(delta7_target) * Decimal(10**6), 2, ROUND_CEILING)}$ \\\\',
        f'Theorem~\\ref{{thm:girth8}} ($g \\ge 8$, Lean~4) & all $n$ & --- & $\\le {fmt_dec(f8_upper, 8, ROUND_CEILING)}$ & $\\le {fmt_dec(exp_g8_upper, 8, ROUND_CEILING)}$ & $\\le +{fmt_dec(dec_from_frac(delta8_target) * Decimal(10**6), 2, ROUND_CEILING)}$ \\\\',
        f'Tutte--Coxeter $(3,8)$-cage $H_{{3,8}}$ (Prop.~\\ref{{prop:tutte-coxeter}}) & $30$ & ${tc_count_tex}$ & ${fmt_dec(ln_tc, 8, ROUND_FLOOR)}$ & ${fmt_dec(exp_tc, 8, ROUND_FLOOR)}$ & $0.00$ \\\\',
    ]
    em.emit_table('tab_benchmarks', '\n'.join(bench_rows))

    em.save()
    print(f'OVERALL: PASS ({len(em.values)} values, {len(em.checks)} checks)')


if __name__ == '__main__':
    main()
