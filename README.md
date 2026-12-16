# Beardwood-Halton-Hammersley TSP Constant: 0.6657537 < C_12a < 0.8342199

Exact zero-float two-sided certificate proving

$$0.6657537 < C_{12} < 0.8342199$$

(improving `[Gu2026]`'s $0.66575 < C_{12} < 0.83422^*$ on **both** sides: $+3.78 \times 10^{-6}$ on the lower bound and $-1.08 \times 10^{-7}$ on the upper bound), conditioned on the same upstream baselines $B_5 \ge 0.66562728386664149$ (`[KC2026]`) and $g_* = 0.8342236$ (`[Du2026-12a]`).

## Method

We retain Alex Gu's Sections 1-8 proof verbatim while eliminating loose intermediate scalar roundings across the full `[KC2026]` parameter uncertainty box ($\kappa \in [0.53999, 0.54001]$, $a \in [0.07999, 0.08001]$):

- **Lower bound (Sections 1-5):** tightened uniform rational caps $r_0 = 0.4998$, $r_1 = 0.3173$, $C_0 = 8.24$, $u_0 = 20.86$, $(b_2, c_2) = (3.835, 17.04)$, $(b_3, c_3) = (4.054, 18.66)$, and unrounded incomplete-gamma tail factors yield $C_{12} \ge 0.6657537818\ldots > 0.6657537$.
- **Upper bound (Sections 6-8):** upgrading the odd-degree alternating Taylor minorants in Section 7.2 from $(T_3, T_7, T_9)$ to $(T_{11}, T_{15}, T_{19})$ and propagating exact outward-rounded intervals for $p_{\mathrm{lb}}, p_{\mathrm{ub}}, \mathbb{P}(G_j)$ yields $C_{12} \le 0.8342198916\ldots < 0.8342199$.

## Verification

```sh
python3 -W error verify_c12a.py
```

- Pure Python 3 standard library (`fractions.Fraction` + arbitrary-precision `int`; zero `float`, zero `math`).
- Runtime: ~0.04s, RSS ~17.5 MB.
- Dual independent outward-rounded transcendental engines (Decimal $10^{60}$ and Binary $2^{200}$) match bit-for-bit, calibrate `[Gu2026]`, and reject `6/6` planted-error negative controls.
