# Refutation of Vaaler's 1979 Conjecture 6 and the Isotropic Section Conjecture for Codimension at Least Two

Verification artifacts and pure-`Init` Lean 4.36.0 formalization accompanying:

**Lluis Eriksson**, *Refutation of Vaaler's 1979 Conjecture 6 and the Isotropic Section Conjecture for Codimension at Least Two, Exact Convolution-Order Dichotomy, and Sharp Bathtub Rigidity* (December 2026).

## Main Results

1. **Theorem 1 (All-dimension refutation of Vaaler's isotropic section conjecture and affine-invariant eq. (5.3)):**
   - Exact product-section law `vol_k(K cap (R^k x {0})) = (L_{K_2} / L_{K_1})^{k(n-k)/n}`.
   - Unconditional cylinder `K_{n,k} = [-a,a]^k x r B_2^{n-k}` refutes the conjecture for every `n >= 3` and `1 <= k <= n-2`, decaying exponentially as `<= (3/2) n^{1/4} (6/(pi e))^{n/8}` along `k = floor(n/2)`.
   - Explicit polytopes from the integer-vertex octagon `P_oct = {|x| <= 2, |y| <= 2, |x|+|y| <= 3}` (`L_{P_oct}^2 = 47/588 < 1/12`, giving `(vol_k)^n = (47/49)^k < 1`) and `B_1^4` (`(vol_1)^5 = 24/25 < 1`).
   - Smooth strictly convex real-analytic non-product counterexamples `K_{n,k}^{(2s)}` (crossing `< 1` at degree 12 in `R^3`).
2. **Theorem 2 (Sharp convolution-order dichotomy for Vaaler's Conjecture 6):**
   - Unconditionally TRUE for `m in {1, 2}` in every dimension `N >= 1`.
   - FALSE for EVERY `m >= 3` in EVERY dimension `N >= 3` on explicit compact symmetric convex cylinders `U_delta` (`delta = 1/(400 m)` for `3 <= m <= 24`, `delta = 1/(3000 m^2)` for `m >= 25`).
   - Exact rational polytopal witness at `m = 3`: `vol_4 = 229/2`, `chi^{(3)}(0) = 229/392 > 9/16` (ratio `458/441`), compact witness `U_{1/500}` with `(499/500)^{12} * (458/441) > 1`.
3. **Theorem 3 (Complete classification of isotropic products of Euclidean balls):**
   - Strict monotonicity `L_{B_2^m} > L_{B_2^{m+1}}` for all `m >= 1`.
   - Four-way equivalence: an isotropic ball product satisfies Vaaler's section bound for all subspaces iff `n_1 = ... = n_r`.
4. **Theorem 4 (Codimension phase transition and exact bathtub rigidity):**
   - Exact equality rigidity for the Milman-Pajor bathtub-isotropic lower bound `vol_k(K cap H) >= (L_{B_2^{n-k}} / L_K)^{n-k}`: equality iff `K = (K cap H) x r B_2^{n-k}` (off-diagonal isotropy kills shear).
   - Unconditional `n = 2` affirmation with unique rotated-square rigidity; codimension-1 threshold `L_K <= 1/sqrt(12)`.

## Verification Layers

| Layer | Command | Status |
|---|---|---|
| 1. Zero-float exact Q + 60-dps FLINT-Arb | `python verify/verify_zero_float.py` | `AST_AUDIT=(0, 0, 0)`, `VERIFY_ZERO_FLOAT_ALL_PASS` |
| 2. 55-digit independent `mpmath` check | `python verify/hp_check.py` | `HP_ALL_PASS` |
| 3. Adversarial test suite | `pytest -v -W error tests/test_suite.py` | 9 passed, 0 warnings |
| 4. Pure-`Init` Lean 4.36.0 (38 supporting lemmas) | `cd lean && lake build --wfail && lake env lean AuditAxioms.lean && lake env leanchecker --fresh VaalerConjecture` | `axioms <= {propext, Quot.sound}`, 0 `sorry`/`admit`/`native_decide` |

## License

MIT License (c) 2026 Lluis Eriksson.
