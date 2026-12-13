# Exact Optimal Constants and Phase Transitions in the Noncommutative Khintchine Inequality

Companion MIT verification repository for *"Exact Optimal Constants and Phase Transitions in the Noncommutative Khintchine Inequality"* (Lluis Eriksson, 2026).

## Main Results

1. **Exact optimal constants for real ensembles on $p \in (2, 3]$ (Theorem 1):** For independent real Gaussian or Rademacher coefficients,
   $$C_{p,\xi}^{\mathrm{Herm}} = 2^{1/p}, \qquad K_{p,\xi}^{\mathrm{NC}} = 1, \qquad M_{p,\xi}^{\mathrm{NC}} = 2^{1/p}.$$
2. **Exact optimal constants for circularly symmetric complex ensembles on $p \in (2, 4]$ and sharp phase transition at $p = 4$ (Theorem 2):** For independent complex Gaussian or Steinhaus ($e^{i\theta_i}$) coefficients, via a complex-pair SVD Laplacian identity and the 2D Divergence Theorem on the unit disk,
   $$K_{p,\xi}^{\mathrm{NC}} = 1, \qquad C_{p,\xi}^{\mathrm{Herm}} = M_{p,\xi}^{\mathrm{NC}} = 2^{1/p} \qquad \forall\, p \in (2, 4],$$
   while $(K_{p,\xi}^{\mathrm{NC}})^p \ge \Gamma(1+p/2)/2 > 1$ for every $p > 4$.
3. **Exact sharp dual constants (Theorem 3):** $L_{q,\xi}^{\mathrm{NC}} = 1$ (and Hermitian decomposition constant $1/2$) on $q \in [3/2, 2)$ for real Gaussian and Rademacher, and on $q \in [4/3, 2)$ for complex Gaussian and Steinhaus, with scalar failure thresholds $q_*^{\mathbb{R}} \approx 1.280426$ and $q_*^{\mathbb{C}} \approx 1.165396$.
4. **Jump discontinuity at $p = 2$, failure of the scalar-Gaussian constant on $(2, p_*^{\mathbb{R}})$, and exact $2 \times 2$ curvature (Theorem 4):** Jump of the dimension-free supremum from $C_2^{\mathrm{Herm}} = 1$ to $\lim_{p \to 2^+} C_p^{\mathrm{Herm}} = \sqrt{2}$; minimal arrowhead counterexamples at $p = 3$ in dimension $d = 8$ (real Gaussian, integer margin $93^2 - 7\cdot 35^2 = 74$) and $d = 17$ (Rademacher, $\pi > 25/8$); exact $2 \times 2$ curvature $\kappa(p) = \frac{p(3-p)}{2(p-1)}$ with certified finite-$\varepsilon$ counterexample at $p = 5/2, \varepsilon = 1/10$.
5. **Endpoint-sharp bound on $p \in [3, 4]$ (Theorem 5):** $\mathbb{E}\operatorname{Tr}|\sum \xi_i A_i|^p \le (p-1)\operatorname{Tr}(V^{p/2})$ for real Gaussian and Rademacher, matching $2$ at $p = 3$ and Buchholz's $3$ at $p = 4$ while strictly improving Mackey-Jordan-Chen-Farrell-Tropp's $(p-1)^{p/2}$ throughout $(3, 4]$.

## Verification Layers

- **Layer (a) (`verify/verify_zero_float.py`):** Self-audited `AST=(0, 0, 0)` exact `Fraction` and 256-bit certified `flint.arb` verifier implementing Certificates `C1` through `C10`.
- **Layer (b) (`verify/hp_check.py`):** Independent 60-digit `mpmath` cross-verification (`HP_ALL_PASS`).
- **Layer (c) (`tests/test_suite.py`):** 16-test `pytest -W error` suite including adversarial negative controls on every sharp boundary.
- **Layer (d) (`lean/`):** Pure `Init`-only Lean 4.36.0 library (`warningAsError = true`, 0 `sorry`/`admit`/`native_decide`, 18/18 audited theorems strictly within `{propext, Quot.sound}`).
- **Layer (e) (`paper/main.tex`, `paper/main.pdf`):** Complete manuscript compiled with zero LaTeX warnings and zero overfull/underfull hboxes.

## Quickstart

```bash
python verify/verify_zero_float.py
python verify/hp_check.py
pytest -W error -v
cd lean && lake build && lake env lean AuditAxioms.lean
```

## License

MIT License (see `LICENSE`).
