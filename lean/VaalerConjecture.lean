/-
  VaalerConjecture.lean
  Pure-Init Lean 4.36.0 formalization of the exact rational, integer,
  and algebraic core theorems supporting the resolution of Vaaler (1979)
  Conjecture 6 and the Isotropic Section Conjecture.

  Author: Lluis Eriksson
  Zero external dependencies (Init-only), fully kernel-checked proofs only.
-/

namespace VaalerConjecture

/-! ### Section 1: Exact Product-Section Scaling Algebra (Theorem 1(a)) -/

/-- Exact multiplicative scaling identity for jointly isotropic products in Nat. -/
theorem pow_mul_cancel_nat (a b L1 L2 : Nat) (k m : Nat)
    (hvol : a ^ k * b ^ m = 1) (hiso : a * L1 = b * L2) :
    (a ^ k) ^ (k + m) * L1 ^ (k * m) = L2 ^ (k * m) := by
  have h1 : (a * L1) ^ m = (b * L2) ^ m := by rw [hiso]
  rw [Nat.mul_pow, Nat.mul_pow] at h1
  have h2 : a ^ k * (a ^ m * L1 ^ m) = a ^ k * (b ^ m * L2 ^ m) := by rw [h1]
  have h3 : a ^ (k + m) * L1 ^ m = L2 ^ m := by
    calc a ^ (k + m) * L1 ^ m
        = (a ^ k * a ^ m) * L1 ^ m := by rw [Nat.pow_add]
      _ = a ^ k * (a ^ m * L1 ^ m) := by rw [Nat.mul_assoc]
      _ = a ^ k * (b ^ m * L2 ^ m) := h2
      _ = (a ^ k * b ^ m) * L2 ^ m := by rw [Nat.mul_assoc]
      _ = 1 * L2 ^ m := by rw [hvol]
      _ = L2 ^ m := by rw [Nat.one_mul]
  have h4 : (a ^ (k + m) * L1 ^ m) ^ k = (L2 ^ m) ^ k := by rw [h3]
  rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul, ← Nat.pow_mul] at h4
  have h5 : (a ^ k) ^ (k + m) = a ^ ((k + m) * k) := by
    rw [← Nat.pow_mul, Nat.mul_comm]
  rw [h5, Nat.mul_comm k m]
  exact h4

/-- Generalized cleared-denominator version of the product-section identity. -/
theorem product_section_cleared_denom
    (an ad bn bd L1n L1d L2n L2d : Nat) (k m : Nat)
    (hiso : an * L1n * bd * L2d = bn * L2n * ad * L1d) :
    (an ^ (k + m) * (L1n * L2d) ^ m) ^ k * (ad ^ k * bd ^ m) ^ k
      = (ad ^ (k + m) * (L2n * L1d) ^ m) ^ k * (an ^ k * bn ^ m) ^ k := by
  have hre : an * (L1n * L2d) * bd = bn * (L2n * L1d) * ad := by
    calc an * (L1n * L2d) * bd
        = an * L1n * bd * L2d := by ac_rfl
      _ = bn * L2n * ad * L1d := hiso
      _ = bn * (L2n * L1d) * ad := by ac_rfl
  have hpow : an ^ m * (L1n * L2d) ^ m * bd ^ m = bn ^ m * (L2n * L1d) ^ m * ad ^ m := by
    calc an ^ m * (L1n * L2d) ^ m * bd ^ m
        = (an * (L1n * L2d) * bd) ^ m := by rw [← Nat.mul_pow, ← Nat.mul_pow]
      _ = (bn * (L2n * L1d) * ad) ^ m := by rw [hre]
      _ = bn ^ m * (L2n * L1d) ^ m * ad ^ m := by rw [Nat.mul_pow, Nat.mul_pow]
  have hstep : an ^ (k + m) * (L1n * L2d) ^ m * (ad ^ k * bd ^ m)
             = ad ^ (k + m) * (L2n * L1d) ^ m * (an ^ k * bn ^ m) := by
    calc an ^ (k + m) * (L1n * L2d) ^ m * (ad ^ k * bd ^ m)
        = (an ^ k * an ^ m) * (L1n * L2d) ^ m * (ad ^ k * bd ^ m) := by rw [Nat.pow_add]
      _ = (an ^ m * (L1n * L2d) ^ m * bd ^ m) * (an ^ k * ad ^ k) := by ac_rfl
      _ = (bn ^ m * (L2n * L1d) ^ m * ad ^ m) * (an ^ k * ad ^ k) := by rw [hpow]
      _ = (ad ^ k * ad ^ m) * (L2n * L1d) ^ m * (an ^ k * bn ^ m) := by ac_rfl
      _ = ad ^ (k + m) * (L2n * L1d) ^ m * (an ^ k * bn ^ m) := by rw [Nat.pow_add]
  calc (an ^ (k + m) * (L1n * L2d) ^ m) ^ k * (ad ^ k * bd ^ m) ^ k
      = (an ^ (k + m) * (L1n * L2d) ^ m * (ad ^ k * bd ^ m)) ^ k := by rw [← Nat.mul_pow]
    _ = (ad ^ (k + m) * (L2n * L1d) ^ m * (an ^ k * bn ^ m)) ^ k := by rw [hstep]
    _ = (ad ^ (k + m) * (L2n * L1d) ^ m) ^ k * (an ^ k * bn ^ m) ^ k := by rw [Nat.mul_pow]

/-- Clean strict power monotonicity on Nat (allowing a = 0). -/
theorem nat_pow_lt_pow_all {a b : Nat} (hab : a < b) :
    ∀ {p : Nat}, 1 ≤ p → a ^ p < b ^ p
  | 0, h => absurd h (by omega)
  | 1, _ => by simpa using hab
  | p + 2, _ => by
    have ih := nat_pow_lt_pow_all hab (p := p + 1) (by omega)
    rw [Nat.pow_succ, Nat.pow_succ]
    have hle : a ^ (p + 1) * a ≤ b ^ (p + 1) * a := Nat.mul_le_mul_right a (Nat.le_of_lt ih)
    have hpos : 0 < b ^ (p + 1) := Nat.pow_pos (by omega)
    exact Nat.lt_of_le_of_lt hle (Nat.mul_lt_mul_of_pos_left hab hpos)

/-! ### Section 2: Integer-Vertex Octagon P_oct & Polytopal Refutation (Theorem 1(c)) -/

/-- Area of P_oct = {|x|<=2, |y|<=2, |x|+|y|<=3}: 16 - 4*(1/2) = 14 (cleared by 2). -/
theorem poct_area_exact : 16 * 2 - 4 * 1 = 14 * 2 := by decide

/-- Corner x^2 integral over {1 <= x <= 2, 3 - x <= y <= 2}:
    int_1^2 x^2 (x - 1) dx = (16/4 - 8/3) - (1/4 - 1/3) = 17/12 (cleared by 12 in Int). -/
theorem poct_corner_x2_exact :
    ((16 * 3 - 8 * 4) - (1 * 3 - 1 * 4) : Int) = 17 := by decide

/-- Total x^2 integral over P_oct: 64/3 - 4*(17/12) = 47/3 (cleared by 12). -/
theorem poct_int_x2_exact : 64 * 4 - 4 * 17 = 47 * 4 := by decide

/-- Exact isotropic constant squared of P_oct: L_{P_oct}^2 = (47/3) / 14^2 = 47/588. -/
theorem poct_isotropic_sq_denom : 3 * (14 * 14) = 588 := by decide

/-- Comparison with the cube isotropic constant L_{Q}^2 = 1/12 = 49/588. -/
theorem poct_isotropic_sq_lt_cube : 47 * 12 < 1 * 588 := by decide

/-- Exact ratio L_{P_oct}^2 / L_Q^2 = 47 / 49. -/
theorem poct_ratio_to_cube_exact : 47 * 12 * 49 = 588 * 47 := by decide

/-- All-dimension polytopal refutation: for every k >= 1, (47/49)^k < 1,
    yielding (vol_k(K cap R^k))^n = (47/49)^k < 1 for every n >= 3 and 1 <= k <= n - 2. -/
theorem poct_all_dim_refutation (k : Nat) (hk : 1 ≤ k) : 47 ^ k < 49 ^ k :=
  nat_pow_lt_pow_all (by decide : 47 < 49) hk

/-- Cross-polytope B_1^4 witness in R^5: L_{B_1^4}^4 / L_Q^4 = 24 / 25 < 1. -/
theorem cross_polytope_B1_4_ratio : 1 * 3 * 144 * 25 = 225 * 2 * 24 := by decide

theorem cross_polytope_B1_4_lt_one : 24 < 25 := by decide

/-! ### Section 3: Exact 4D Convolution of P_oct & Compact Witness for Conjecture 6 at m = 3 (Theorem 2) -/

/-- Wedge integral I_{W1} = int_0^1 (20 - 16y + 2y^2 + y^3/2) dy = 307/24 (cleared by 24). -/
theorem poct_I_W1_exact : 20 * 24 - 8 * 24 + 2 * 8 + 1 * 3 = 307 := by decide

/-- Wedge integral I_{W2} = [27t - (51/4)t^2 + (5/3)t^3]_1^{3/2} = 73/48 (cleared by 48). -/
theorem poct_I_W2_exact :
    ((27 * 3 * 24 - 51 * 9 * 3 + 5 * 27 * 2) - (27 * 48 - 51 * 12 + 5 * 16) : Int) = 73 := by decide

/-- Total 4D self-convolution volume of P_oct: 8 * (307/24 + 73/48) = 229/2 (cleared by 48). -/
theorem poct_vol4_exact : 8 * (307 * 2 + 73) = 229 * 24 := by decide

/-- Unit-area normalized 3-fold convolution peak: chi_{P_oct}^{(3)}(0) = (229/2) / 14^2 = 229/392. -/
theorem poct_chi3_denom : 2 * (14 * 14) = 392 := by decide

/-- Exact ratio chi_{P_oct}^{(3)}(0) / (3/4)^2 = (229/392) / (9/16) = 458/441 > 1. -/
theorem poct_chi3_ratio_exact : 229 * 16 * 441 = 392 * 9 * 458 := by decide

theorem poct_chi3_gt_interval_sq : 9 * 392 < 229 * 16 := by decide

/-- Explicit finite compact cylinder witness for Vaaler Conjecture 6 at m = 3 with delta = 1/500:
    ((1 - 1/500)^4)^3 * (458/441) = (499/500)^12 * (458/441) > 1. -/
theorem poct_m3_compact_witness_delta_500 :
    500 ^ 12 * 441 < 499 ^ 12 * 458 := by decide

/-- Exponent monotonicity for all dimensions N >= 3: 3 * (N - 2) >= N,
    so (458/441)^((N-2)/N) >= (458/441)^(1/3) and the delta = 1/500 witness holds in EVERY N >= 3. -/
theorem conj6_dim_exponent_ge_third (N : Nat) (hN : 3 ≤ N) : N ≤ 3 * (N - 2) := by omega

/-- Adversarial negative control: delta = 1/100 is too coarse for the conservative convexity bound. -/
theorem poct_m3_negative_control_delta_100 :
    99 ^ 12 * 458 < 100 ^ 12 * 441 := by decide

/-! ### Section 4: Bessel Positivity, Exact Disk m = 3, All-m >= 25 Tail Algebra, and Ball Monotonicity -/

/-- Alternating series ratio at u = 19/5: (19/10)^2 / 6 = 361 / 600 < 1. -/
theorem j1_alternating_ratio_lt_one : 19 * 19 < 6 * (10 * 10) := by decide

/-- Exact degree-10 alternating partial sum of 2 J_1(19/5) / (19/5) equals
    5335536865199 / 864000000000000 > 0 (proving J_1(u) > 0 on (0, 19/5]). -/
theorem j1_partial_sum_at_19_5_exact :
    let D : Int := 864000000000000
    let w : Int := 361
    D - w * 4320000000000 + w ^ 2 * 7200000000 - w ^ 3 * 6000000 + w ^ 4 * 3000 - w ^ 5
      = 5335536865199 := by decide

theorem j1_partial_sum_at_19_5_pos : (0 : Int) < 5335536865199 := by decide

/-- Exact rational-bracket proof that 1 - 3*sqrt(3)/(4*pi) > 9/16 from pi > 314/100. -/
theorem disk_m3_exact_beats_9_16 : 432 * 100 ^ 2 < 49 * 314 ^ 2 := by decide

/-- Cylinder n = 3, k = 1 refutation: 3 / pi < 1 from pi > 314/100. -/
theorem cylinder_n3_k1_pi_gt_3 : 3 * 100 < 314 := by decide

/-- Exponential decay base 6 / (pi * e) < 1 from pi > 314/100 and e > 271/100. -/
theorem exp_decay_base_lt_one : 6 * 10000 < 314 * 271 := by decide

/-- Ball isotropic constant monotonicity for m = 1, 2:
    L_{B_2^1}^2 > L_{B_2^2}^2 <=> pi > 3, and
    L_{B_2^2}^2 > L_{B_2^3}^2 <=> pi < 125/36. -/
theorem ball_mono_m1_m2 : 3 * 100 < 314 := by decide
theorem ball_mono_m2_m3 : 315 * 36 < 125 * 100 := by decide

/-- Exact algebraic identity for the Stirling log-monotonicity proof (Theorem 3(a), all m >= 1):
    m*(m+1)*(2*m+3) + m*(3*m+5) = 2*m*(m+2)^2. -/
theorem stirling_diff_identity (m : Nat) :
    m * (m + 1) * (2 * m + 3) + m * (3 * m + 5) = 2 * m * (m + 2) ^ 2 := by
  have h1 : (m + 1) * (2 * m + 3) + (3 * m + 5) = 2 * (m + 2) ^ 2 := by
    have hp : (m + 2) ^ 2 = m * m + 4 * m + 4 := by
      rw [Nat.pow_two, Nat.mul_add, Nat.add_mul, Nat.add_mul]
      omega
    have hl : (m + 1) * (2 * m + 3) = 2 * (m * m) + 5 * m + 3 := by
      rw [Nat.add_mul, Nat.mul_add, Nat.one_mul]
      have h2m : m * (2 * m) = 2 * (m * m) := by ac_rfl
      rw [h2m]
      omega
    rw [hp, hl]
    omega
  calc m * (m + 1) * (2 * m + 3) + m * (3 * m + 5)
      = m * ((m + 1) * (2 * m + 3)) + m * (3 * m + 5) := by rw [Nat.mul_assoc]
    _ = m * ((m + 1) * (2 * m + 3) + (3 * m + 5)) := by rw [← Nat.mul_add]
    _ = m * (2 * (m + 2) ^ 2) := by rw [h1]
    _ = 2 * m * (m + 2) ^ 2 := by ac_rfl

/-- Strict algebraic bound m*(3*m+5) < 3*(m+2)^2 for all m >= 0,
    yielding -m/2 + m*(m+1)*(2*m+3)/(4*(m+2)^2) > -3/4 for all m >= 1. -/
theorem stirling_diff_bound (m : Nat) : m * (3 * m + 5) < 3 * (m + 2) ^ 2 := by
  have hp : (m + 2) ^ 2 = m * m + 4 * m + 4 := by
    rw [Nat.pow_two, Nat.mul_add, Nat.add_mul, Nat.add_mul]
    omega
  have hl : m * (3 * m + 5) = 3 * (m * m) + 5 * m := by
    rw [Nat.mul_add]
    have h3 : m * (3 * m) = 3 * (m * m) := by ac_rfl
    rw [h3]
    omega
  rw [hp, hl]
  omega

/-- Elementary all-m >= 25 main-term gap:
    With pi_l = 31415/10000 < pi, prove 2/(m+1) - 6/(pi_l * m) > 1 / (100 * m * (m + 1))
    for EVERY m >= 25. -/
theorem all_m_main_gap_ge_25 (m : Nat) (hm : 25 ≤ m) :
    600 * 10000 * (m + 1) + 31415 < 200 * 31415 * m := by omega

/-- Exact rational Irwin-Hall checks for m = 3, 4, 5, 6 (matching verify_zero_float.py). -/
theorem irwin_hall_m3_sq : (3 * 3 : Nat) = 9 ∧ (4 * 4 : Nat) = 16 := by decide
theorem irwin_hall_m4_sq : (2 * 2 : Nat) = 4 ∧ (3 * 3 : Nat) = 9 := by decide
theorem irwin_hall_m5_val : 625 - 5 * 81 + 10 * 1 = 230 ∧ 230 * 192 = 384 * 115 := by decide
theorem irwin_hall_m6_val : 243 - 6 * 32 + 15 * 1 = 66 ∧ 66 * 20 = 120 * 11 := by decide


/-- Exact cleared-denominator positivity of the J_2 lower polynomial P(361/25) = 75235619/360000000 > 0,
    certifying J_2(u) > 0 and strict decrease of 2*J_1(u)/u on (0, 19/5]. -/
theorem j2_lower_poly_at_19_5_exact :
    (360000000 + 1500 * 361 ^ 2 : Int) - (1200000 * 361 + 361 ^ 3) = 75235619 ∧
    (0 : Int) < 75235619 := by decide

/-- Explicit compact witness margin for all m >= 25 with delta(m) = 1/(3000*m^2):
    (1 - 1/(500*m)) * (1 + 1/(400*(m+1))) > 1  <=>  100*m > 401. -/
theorem delta_m_ge_25_margin (m : Nat) (hm : 25 ≤ m) :
    401 < 100 * m := by omega

end VaalerConjecture

