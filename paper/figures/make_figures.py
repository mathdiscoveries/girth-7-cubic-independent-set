#!/usr/bin/env python3
"""Generate publication-grade 300-DPI figures for
girth-7-cubic-independent-set (Draft 3).

Outputs:
- figures/hero_girth7.png: Two-panel visual overview showing (a) the 99.53%+
  closure of the Heawood-to-Tutte-Coxeter free-energy gap on a logarithmic
  excess scale, and (b) the pure-kernel Lean 4 proof pipeline from depth-2 head
  and depth-3 Aut(T_3)-orbit induction (5,195 orbits) to 13 Bernstein intervals.
- figures/fig_interval_budget.png: Two-panel diagnostic showing (a) the
  per-interval free-energy excess above Tutte-Coxeter across all 14 intervals
  on [0, 1], and (b) the Tutte-Coxeter occupancy fraction alpha_{H}(t) vs
  certified degree-4 upper envelope u(t) across [0, 1].
"""

# Standard Library
from fractions import Fraction
import math
from pathlib import Path
import sys

# Third Party
import matplotlib
matplotlib.use('Agg')
import matplotlib.patches as mpatches
import matplotlib.pyplot as plt
import numpy as np

sys.path.insert(0, str(Path(__file__).resolve().parent.parent))
import compute as comp

NAVY = '#14325C'
TEAL = '#1B7F79'
CORAL = '#C94A38'
AMBER = '#C8841E'
SLATE = '#4A5568'
LIGHT_BG = '#F7F9FC'
GRID = '#D9E1EC'


def make_hero(out_path: Path) -> None:
    plt.rcParams.update({
        'font.family': 'DejaVu Sans',
        'font.size': 9.2,
        'axes.edgecolor': SLATE,
        'axes.linewidth': 0.8,
    })
    fig, (ax1, ax2) = plt.subplots(
        1, 2, figsize=(10.2, 3.35), gridspec_kw={'width_ratios': [1.05, 1.05]}
    )
    fig.patch.set_facecolor('white')

    # --- Panel A: Free-energy excess above Tutte-Coxeter (log scale) ---
    ln_h = math.log(458) / 14.0
    ln_tc = math.log(476187) / 30.0
    gap_h = (ln_h - ln_tc) * 1e6
    d7 = 8.586237239455637230
    d8 = 8.404413609419833539

    labels = [
        'Heawood $H_{3,6}$\n(Perarnau\u2013Perkins\nCor. 6, $g \\geq 5$)',
        'Theorem 2\n(Lean 4, $g \\geq 7$)',
        'Theorem 3\n(Lean 4, $g \\geq 8$)',
    ]
    vals = [gap_h, d7, d8]
    cols = [SLATE, NAVY, TEAL]
    y_pos = np.arange(len(labels))

    ax1.set_facecolor(LIGHT_BG)
    ax1.barh(y_pos, vals, height=0.52, color=cols, edgecolor='white', linewidth=0.9, zorder=3)
    ax1.set_xscale('log')
    ax1.set_xlim(1.0, 9000.0)
    ax1.set_yticks(y_pos)
    ax1.set_yticklabels(labels, fontsize=8.3, color=NAVY)
    ax1.invert_yaxis()
    ax1.set_xlabel(r'Free-energy excess above $\frac{1}{30}\ln 476{,}187$ ($\times 10^{-6}$)', fontsize=8.7, color=NAVY)
    ax1.set_title('(a) $99.53\\%$ of the Heawood\u2013Tutte\u2013Coxeter gap closed',
                  fontsize=9.6, fontweight='bold', color=NAVY, pad=6, loc='left')
    ax1.grid(axis='x', linestyle=':', color=GRID, linewidth=0.8)
    ax1.spines['top'].set_visible(False)
    ax1.spines['right'].set_visible(False)

    ax1.text(gap_h * 1.18, 0, f'+{math.ceil(gap_h * 100) / 100:.2f}', va='center', ha='left',
             fontsize=8.3, fontweight='bold', color=SLATE)
    ax1.text(d7 * 1.22, 1, r'$\leq +8.59$ ($99.53\%$ closed)', va='center', ha='left',
             fontsize=8.3, fontweight='bold', color=NAVY)
    ax1.text(d8 * 1.22, 2, r'$\leq +8.41$ ($99.54\%$ closed)', va='center', ha='left',
             fontsize=8.3, fontweight='bold', color=TEAL)

    # --- Panel B: Pure-Kernel Lean 4 Proof Architecture ---
    ax2.set_xlim(-0.35, 6.45)
    ax2.set_ylim(-0.12, 3.62)
    ax2.axis('off')
    ax2.set_title(r'(b) Pure-kernel Lean 4 certificate pipeline ($0$ external axioms)',
                  fontsize=9.6, fontweight='bold', color=NAVY, pad=6, loc='left')

    boxes = [
        (0.18, 2.52, 2.86, 0.88, '#EAF2FB', NAVY,
         'Depth-2 Head $[0, \\frac{1}{32}]$',
         '10 views, deg-7 dual,\ndeg-12 Bernstein'),
        (3.38, 2.52, 2.94, 0.88, '#E8F6F4', TEAL,
         'Depth-3 Bulk $[\\frac{1}{32}, 1]$',
         '13 intervals, deg-4 $u(t)$,\ndeg-2 $\\nu_j(t)$'),
        (0.18, 1.30, 2.86, 0.88, '#FDF2E9', AMBER,
         'Girth $\\geq 8$ (56 triples)',
         'Branch factoring,\n4 certificate slices'),
        (3.38, 1.30, 2.94, 0.88, '#FCECE9', CORAL,
         'Girth $\\geq 7$ (5,195 orbits)',
         '$|\\mathrm{Aut}(T_3)|=3072$,\n16 ind. + 128 cert. shards'),
        (0.55, 0.06, 5.50, 0.86, '#EAF2FB', NAVY,
         'MVT Telescoping + Rational $\\mathrm{atanh}$ Log Bounds',
         'Thms. 2 & 3 + Prop. 4 $i(H_{3,8}) = 476{,}187$ (358 Lean decls)'),
    ]
    for x, y, w, h, fc, ec, title, sub in boxes:
        ax2.add_patch(mpatches.FancyBboxPatch(
            (x, y), w, h, boxstyle='round,pad=0.06',
            facecolor=fc, edgecolor=ec, linewidth=1.15,
        ))
        is_multi = '\n' in sub
        ax2.text(x + w / 2, y + h * (0.74 if is_multi else 0.68), title,
                 ha='center', va='center',
                 fontsize=8.2, fontweight='bold', color=ec if ec != AMBER else '#8C5310')
        ax2.text(x + w / 2, y + h * (0.30 if is_multi else 0.28), sub,
                 ha='center', va='center', linespacing=1.15,
                 fontsize=7.2, color=SLATE)

    akw = dict(arrowstyle='-|>,head_width=0.20,head_length=0.28', lw=1.25)
    ax2.annotate('', xy=(1.61, 0.98), xytext=(1.61, 1.24), arrowprops=dict(color=AMBER, **akw))
    ax2.annotate('', xy=(4.85, 0.98), xytext=(4.85, 1.24), arrowprops=dict(color=CORAL, **akw))
    ax2.annotate('', xy=(2.25, 2.24), xytext=(4.05, 2.46), arrowprops=dict(color=TEAL, **akw))
    ax2.annotate('', xy=(4.85, 2.24), xytext=(4.85, 2.46), arrowprops=dict(color=TEAL, **akw))
    ax2.annotate('', xy=(0.48, 0.49), xytext=(0.12, 2.96),
                 arrowprops=dict(color=NAVY, connectionstyle='arc3,rad=0.28', **akw))

    plt.tight_layout(w_pad=1.5)
    fig.savefig(out_path, dpi=300, bbox_inches='tight')
    plt.close(fig)


def make_interval_budget(out_path: Path) -> None:
    plt.rcParams.update({
        'font.family': 'DejaVu Sans',
        'font.size': 9.0,
        'axes.edgecolor': SLATE,
        'axes.linewidth': 0.8,
    })
    fig, (ax1, ax2) = plt.subplots(
        1, 2, figsize=(10.2, 3.30), gridspec_kw={'width_ratios': [1.12, 1.0]}
    )
    fig.patch.set_facecolor('white')

    tc_poly = comp.indep_poly_exact(comp.TC_ADJ)

    def tc_log_p(t: Fraction) -> float:
        val = comp.poly_eval_frac(tc_poly, t)
        return math.log(float(val)) / 30.0

    # --- Panel A: Per-interval excess above Tutte-Coxeter (x 10^-6) ---
    head_r = float(comp.head_upper_rat())
    tc_head = tc_log_p(Fraction(1, 32))
    g7_exc = [(head_r - tc_head) * 1e6]
    g8_exc = [(head_r - tc_head) * 1e6]
    tick_lbls = ['1/32']
    for c7, c8 in zip(comp.G7_CERTS, comp.G8_CERTS):
        a_n, b_n, q_d, _, _ = c7
        a_f, b_f = Fraction(a_n, q_d), Fraction(b_n, q_d)
        tc_inc = tc_log_p(b_f) - tc_log_p(a_f)
        g7_exc.append((float(comp.interval_upper_rat(c7)) - tc_inc) * 1e6)
        g8_exc.append((float(comp.interval_upper_rat(c8)) - tc_inc) * 1e6)
        tick_lbls.append(f'{b_f.numerator}/{b_f.denominator}' if b_f.denominator != 1 else '1')

    x = np.arange(len(g7_exc))
    w = 0.38
    ax1.set_facecolor(LIGHT_BG)
    ax1.bar(x - w / 2, g7_exc, width=w, color=NAVY, label=r'Girth $\geq 7$ (Thm. 2)', zorder=3)
    ax1.bar(x + w / 2, g8_exc, width=w, color=TEAL, label=r'Girth $\geq 8$ (Thm. 3)', zorder=3)
    ax1.set_xticks(x)
    ax1.set_xticklabels(tick_lbls, rotation=42, ha='right', fontsize=7.5)
    ax1.set_xlabel('Right endpoint of subinterval on $[0, 1]$', fontsize=8.6, color=NAVY)
    ax1.set_ylabel(r'Interval excess above $H_{3,8}$ ($\times 10^{-6}$)', fontsize=8.6, color=NAVY)
    ax1.set_title('(a) Per-interval free-energy slack budget', fontsize=9.6,
                  fontweight='bold', color=NAVY, pad=6, loc='left')
    ax1.legend(loc='upper left', fontsize=8.0, frameon=True, facecolor='white', edgecolor=GRID)
    ax1.grid(axis='y', linestyle=':', color=GRID, linewidth=0.8)
    ax1.spines['top'].set_visible(False)
    ax1.spines['right'].set_visible(False)

    # --- Panel B: Occupancy fraction alpha_H(t) vs certified dual u(t) ---
    ts = np.linspace(0.0, 1.0, 400)
    # Exact alpha_{H}(t) = (t P'(t)) / (30 P(t))
    tc_alpha = []
    u7_vals = []
    for t in ts:
        p_val = sum(c * (t ** k) for k, c in enumerate(tc_poly))
        dp_val = sum(k * c * (t ** k) for k, c in enumerate(tc_poly))
        tc_alpha.append(dp_val / (30.0 * p_val))
        if t <= 1.0 / 32.0:
            u = sum(c * (t ** k) for k, c in enumerate(comp.D2_HEAD_U)) / comp.D2_SCALE
        else:
            u = np.nan
            for a_n, b_n, q_d, d_s, uc in comp.G7_CERTS:
                if a_n / q_d - 1e-12 <= t <= b_n / q_d + 1e-12:
                    u = sum(c * (t ** k) for k, c in enumerate(uc)) / d_s
                    break
        u7_vals.append(u)

    diff_ppm = (np.array(u7_vals) - np.array(tc_alpha)) * 1e5
    ax2.set_facecolor(LIGHT_BG)
    ax2.plot(ts, tc_alpha, color=TEAL, linewidth=2.0, label='Tutte\u2013Coxeter $\\alpha_{H_{3,8}}(t)$', zorder=3)
    ax2.plot(ts, u7_vals, color=CORAL, linewidth=1.2, linestyle='--',
             label=r'Certified $g \geq 7$ upper dual $u(t)$', zorder=4)
    ax2.set_xlim(0.0, 1.0)
    ax2.set_ylim(0.0, 0.34)
    ax2.set_xlabel(r'Fugacity $t \in [0, 1]$', fontsize=8.6, color=NAVY)
    ax2.set_ylabel(r'Occupancy fraction $\alpha(t)$', fontsize=8.6, color=NAVY)
    ax2.set_title('(b) Tutte\u2013Coxeter occupancy vs certified dual', fontsize=9.6,
                  fontweight='bold', color=NAVY, pad=6, loc='left')
    ax2.legend(loc='lower right', fontsize=8.0, frameon=True, facecolor='white', edgecolor=GRID)
    ax2.grid(True, linestyle=':', color=GRID, linewidth=0.8)
    ax2.spines['top'].set_visible(False)
    ax2.spines['right'].set_visible(False)

    # Inset text noting max gap visually indistinguishable at full scale
    max_gap = float(np.nanmax(np.array(u7_vals) - np.array(tc_alpha)))
    exp = int(math.floor(math.log10(max_gap)))
    mant = max_gap / (10.0 ** exp)
    ax2.text(
        0.04, 0.295,
        f'Curves agree to within\n$\\max_{{t\\in[0,1]}}(u(t)-\\alpha_{{H}}(t)) \\approx {mant:.1f} \\times 10^{{{exp}}}$',
        fontsize=7.8, color=NAVY, va='top', ha='left',
        bbox=dict(boxstyle='round,pad=0.3', facecolor='white', edgecolor=GRID, lw=0.8),
    )

    plt.tight_layout(w_pad=1.5)
    fig.savefig(out_path, dpi=300, bbox_inches='tight')
    plt.close(fig)


def main() -> None:
    figdir = Path(__file__).resolve().parent
    make_hero(figdir / 'hero_girth7.png')
    make_interval_budget(figdir / 'fig_interval_budget.png')
    print('Wrote hero_girth7.png and fig_interval_budget.png')


if __name__ == '__main__':
    main()
