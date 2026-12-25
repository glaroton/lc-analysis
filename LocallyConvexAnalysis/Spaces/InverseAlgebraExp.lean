/-
Copyright (c) 2026 glaroton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: glaroton
-/
module

public import LocallyConvexAnalysis.Spaces.InverseAlgebra
public import LocallyConvexAnalysis.Analytic.HomogeneousSeries
public import LocallyConvexAnalysis.Analytic.RealSeries
public import LocallyConvexAnalysis.Calculus.Integral.Existence
public import LocallyConvexAnalysis.Calculus.Operations

/-! # The exponential function of a Mackey complete continuous inverse algebra

Let `A` be a Mackey complete continuous inverse algebra. The exponential series
`exp x = ∑ xⁿ / n!` converges in `A`, the map `exp : A → A` is real analytic (complex analytic
if `A` is complex) with values in the units,
`exp (x + y) = exp x · exp y` for commuting `x`, `y`, and `d/dt exp (t x) = x exp (t x)`
([GN26, Example 5.6.9]). In `lc-lie-groups` this gives the exponential function of the Lie
group `A^×`.

## Main definitions

* `expSum x`: the sum of the exponential series (junk value `0` if it does not converge).

## Main results

* `exists_pow_bound`: in a complex continuous inverse algebra (no completeness), the powers of
  an element grow at most geometrically: `{ρⁿ xⁿ}` is bounded for some `ρ > 0`. It follows from
  the Neumann series `hasPowerSeriesOnDisc_resolvent`: `(1 - z x)⁻¹ = ∑ zⁿ xⁿ` on every disc
  where the left-hand side is defined.
* `hasSum_expSum`: **the exponential series converges** in a Mackey complete continuous inverse
  algebra.
* `expSum_add`, `expSum_neg_mul`, `isUnit_expSum`: `exp (x + y) = exp x · exp y` for commuting
  `x`, `y`; `exp x` is invertible.
* `hasDirDerivAt_expSum_smul`, `hasDirDerivAt_expSum_zero`: `d/dt exp (t x) = x exp (t x)` and
  `d exp (0) = id`.
* `smoothMBOn_expSum`: **`exp` is smooth**.
* `ComplexCIA.complexAnalyticOn_expSum`, `realAnalyticOn_expSum`: **`exp` is complex analytic**
  on a complex algebra, and **real analytic** on a real one.
* `ComplexCIA.hasWeakIntegral_expIntegrand`: the Cauchy integral formula
  `exp x = (2πi)⁻¹ ∮_{|ζ| = R} e^ζ (ζ - x)⁻¹ dζ`, as a weak integral.

## Implementation notes

* The statements for a complex algebra are in the namespace `ComplexCIA`; the real case follows
  through the complexification `A_ℂ`, a Mackey complete complex continuous inverse algebra
  ([GN26, Lemma 2.2.17]), whose exponential extends that of `A` (`ofReal_expSum`).
* Glöckner–Neeb obtain the exponential from the holomorphic functional calculus of `A_ℂ`. Here
  only the function `e^ζ` is used. The series converges because the partial sums are
  Mackey–Cauchy, by the geometric bound on the powers. The functional equation is not proved with
  Cauchy products: `t ↦ exp (-t z) c(t)` has derivative zero for every solution of `c' = z c`.
  The smoothness comes from the integral formula, by differentiation under the integral sign:
  in a locally convex algebra which is not normable, the series need not converge uniformly on a
  neighbourhood.
* The integral formula is checked against the series one functional at a time, with the scalar
  Cauchy formula for the coefficients of `e^ζ` and dominated convergence.
* For the analyticity, the differential of `exp` is computed by differentiation under the
  integral sign; the differential of the integrand, `h ↦ e^ζ ζ (ζ - x)⁻¹ h (ζ - x)⁻¹`, is complex
  linear, so `exp` is holomorphic on `A_ℂ`, hence complex analytic. The exponential of a real
  algebra is the restriction of that of `A_ℂ`.

## References

* [H. Glöckner, K.-H. Neeb, *Infinite-Dimensional Lie Groups*][GN26]
-/

@[expose] public section

open Set Filter Function Metric
open scoped Topology Real Ring Nat

noncomputable section

namespace LocallyConvex.Analysis

universe u

/-- The sum of the exponential series `∑ xⁿ / n!` (junk value `0` if it does not converge). -/
def expSum {A : Type*} [Ring A] [Module ℝ A] [TopologicalSpace A] (x : A) : A :=
  ∑' n : ℕ, ((n ! : ℝ)⁻¹) • x ^ n

/-! ### Curves in a topological algebra -/

section Curves

variable {A : Type u} [Ring A] [Module ℝ A] [IsScalarTower ℝ A A] [SMulCommClass ℝ A A]
  [TopologicalSpace A] [IsTopologicalRing A] [ContinuousSMul ℝ A]

omit [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] in
/-- A differentiable curve is continuous. -/
theorem HasDirDerivAt.tendsto_curve {c : ℝ → A} {s : ℝ} {c' : A} (h : HasDirDerivAt c s 1 c') :
    Tendsto (fun t : ℝ ↦ c (s + t • 1)) (𝓝[≠] 0) (𝓝 (c s)) := by
  have h0 : Tendsto (fun t : ℝ ↦ t) (𝓝[≠] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have h1 := (h0.smul h).add_const (c s)
  rw [zero_smul, zero_add] at h1
  refine h1.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : t ≠ 0)
  rw [smul_smul, mul_inv_cancel₀ ht, one_smul, sub_add_cancel]

/-- The product rule for curves in a topological algebra. -/
theorem HasDirDerivAt.mul_curve {a b : ℝ → A} {s : ℝ} {a' b' : A}
    (ha : HasDirDerivAt a s 1 a') (hb : HasDirDerivAt b s 1 b') :
    HasDirDerivAt (fun t ↦ a t * b t) s 1 (a' * b s + a s * b') := by
  have h := (ha.mul hb.tendsto_curve).add (hb.const_mul (a s))
  refine h.congr' (Eventually.of_forall fun t ↦ ?_)
  simp only [smul_mul_assoc, mul_smul_comm, ← smul_add]
  congr 1
  noncomm_ring

end Curves

section CurvesLC

variable {A : Type u} [AddCommGroup A] [Module ℝ A] [TopologicalSpace A]
  [IsTopologicalAddGroup A] [ContinuousSMul ℝ A] [LocallyConvexSpace ℝ A] [T2Space A]

/-- A curve with vanishing derivative is constant. -/
theorem eq_of_hasDirDerivAt_curve_zero {e : ℝ → A} (h : ∀ s, HasDirDerivAt e s 1 0) (s t : ℝ) :
    e s = e t := by
  rw [SeparatingDual.eq_iff_forall_dual_eq (R := ℝ)]
  intro ψ
  have hd : ∀ r, HasDerivAt (fun r ↦ ψ (e r)) 0 r := fun r ↦ by
    have h1 := (h r).clm_comp_real ψ
    rw [map_zero] at h1
    rw [hasDerivAt_iff_tendsto_slope_zero]
    unfold HasDirDerivAt at h1
    simpa [smul_eq_mul] using h1
  exact is_const_of_deriv_eq_zero (fun r ↦ (hd r).differentiableAt) (fun r ↦ (hd r).deriv) s t

end CurvesLC

section Series

variable {A : Type u} [AddCommGroup A] [TopologicalSpace A] [IsTopologicalAddGroup A]

/-- A series from its tail. -/
theorem hasSum_of_hasSum_succ {g : ℕ → A} {y : A} (h : HasSum (fun n ↦ g (n + 1)) y) :
    HasSum g (y + g 0) := by
  simpa using (hasSum_nat_add_iff 1).mp h

end Series

/-! ### Complex continuous inverse algebras: the powers of an element -/

section Complex

variable {A : Type u} [Ring A] [Module ℝ A] [Module ℂ A] [IsScalarTower ℝ ℂ A]
  [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] [IsScalarTower ℂ A A] [SMulCommClass ℂ A A]
  [TopologicalSpace A] [IsTopologicalRing A] [ContinuousSMul ℂ A] [LocallyConvexSpace ℝ A]
  [T2Space A] [ContinuousInverseAlgebra A]

attribute [local instance] continuousSMul_real_of_complex polynormableSpace_complex

/-- The resolvent `z ↦ (1 - z x)⁻¹` is complex analytic on its domain. -/
theorem cAnalyticOn_resolvent (x : A) :
    CAnalyticOn (fun z : ℂ ↦ Ring.inverse (1 + z • -x)) {z : ℂ | IsUnit (1 + z • -x)} :=
  (complexAnalyticOn_inverse.gateauxAnalyticOn ContinuousInverseAlgebra.isOpen_units) 1
    isUnit_one (-x)

/-- `1 - z x` is invertible for small `z`. -/
theorem exists_radius_resolvent (x : A) :
    ∃ r > 0, ∀ z : ℂ, ‖z‖ ≤ r → IsUnit (1 + z • -x) := by
  have hO : IsOpen {z : ℂ | IsUnit (1 + z • -x)} := (cAnalyticOn_resolvent x).isOpen
  obtain ⟨ε, hε, hεU⟩ := Metric.isOpen_iff.1 hO 0 (by simp)
  exact ⟨ε / 2, half_pos hε, fun z hz ↦ hεU (by
    rw [mem_ball, dist_eq_norm, sub_zero]; linarith)⟩

/-- **The Neumann series**: if `1 - z x` is invertible for `‖z‖ ≤ r`, then
`(1 - z x)⁻¹ = ∑ zⁿ xⁿ` for `‖z‖ < r`. -/
theorem hasPowerSeriesOnDisc_resolvent {x : A} {r : ℝ} (hr : 0 < r)
    (hx : ∀ z : ℂ, ‖z‖ ≤ r → IsUnit (1 + z • -x)) :
    HasPowerSeriesOnDisc (fun z : ℂ ↦ Ring.inverse (1 + z • -x)) (fun n ↦ x ^ n) 0 r := by
  set f : ℂ → A := fun z ↦ Ring.inverse (1 + z • -x) with hf
  have hsub : closedBall (0 : ℂ) r ⊆ {z : ℂ | IsUnit (1 + z • -x)} := fun z hz ↦
    hx z (by simpa [mem_closedBall, dist_eq_norm] using hz)
  obtain ⟨a, ha⟩ : ∃ a : ℕ → A, HasPowerSeriesOnDisc f a 0 r :=
    ⟨_, (cAnalyticOn_resolvent x).hasPowerSeriesOnDisc hr hsub⟩
  have hfe : ∀ z : ℂ, ‖z‖ < r → f (0 + z) = z • (x * f (0 + z)) + 1 := by
    intro z hz
    have h1 : (1 + z • -x) * f z = 1 := Ring.mul_inverse_cancel _ (hx z hz.le)
    rw [zero_add]
    have h2 : f z - z • (x * f z) = 1 := by
      rw [← h1, add_mul, one_mul, smul_mul_assoc, neg_mul, smul_neg]; abel
    rw [← h2]; abel
  have hb : HasPowerSeriesOnDisc f (fun n ↦ if n = 0 then 1 else x * a (n - 1)) 0 r := by
    intro z hz
    have h2 := ((ha z hz).mul_left x).const_smul z
    have h3 : HasSum (fun n : ℕ ↦ (fun m : ℕ ↦ z ^ m •
        (if m = 0 then (1 : A) else x * a (m - 1))) (n + 1)) (z • (x * f (0 + z))) := by
      convert h2 using 1
      funext n
      simp only [Nat.add_one_ne_zero, ite_false, Nat.add_sub_cancel, mul_smul_comm, smul_smul,
        pow_succ']
    have h4 := hasSum_of_hasSum_succ (g := fun m : ℕ ↦ z ^ m •
        (if m = 0 then (1 : A) else x * a (m - 1))) h3
    rw [hfe z hz]
    simpa using h4
  have hab := ha.coeff_unique hb hr hr
  have han : ∀ n, a n = x ^ n := by
    intro n
    induction n with
    | zero => have h := congrFun hab 0; simpa using h
    | succ n ih =>
      have h := congrFun hab (n + 1)
      simp only [Nat.add_one_ne_zero, ite_false, Nat.add_sub_cancel] at h
      rw [h, ih, pow_succ']
  have : a = fun n ↦ x ^ n := funext han
  rw [← this]
  exact ha

/-- **The powers of an element of a continuous inverse algebra grow at most geometrically**:
there is `ρ > 0` such that `{ρⁿ xⁿ}` is bounded. -/
theorem exists_pow_bound (x : A) : ∃ ρ > 0, ∀ q : Seminorm ℂ A, Continuous q →
    ∃ C, 0 ≤ C ∧ ∀ n, ρ ^ n * q (x ^ n) ≤ C := by
  obtain ⟨r, hr, hx⟩ := exists_radius_resolvent x
  exact ⟨r / 2, half_pos hr, fun q hq ↦
    (hasPowerSeriesOnDisc_resolvent hr hx).exists_bound hq (half_pos hr).le (half_lt_self hr)⟩

/-! ### The exponential series -/

variable [MackeyComplete A]

namespace ComplexCIA

/-- **The exponential series converges** in a Mackey complete complex continuous inverse
algebra. -/
theorem hasSum_expSum (x : A) : HasSum (fun n : ℕ ↦ ((n ! : ℝ)⁻¹) • x ^ n) (expSum x) := by
  obtain ⟨ρ, hρ, hb⟩ := exists_pow_bound x
  have hex : ∃ s, HasSum (fun n : ℕ ↦ ((n ! : ℝ)⁻¹) • x ^ n) s := by
    refine MackeyComplete.exists_hasSum_of_geometric (θ := 1 / 2) (by norm_num) (by norm_num)
      fun q hq ↦ ?_
    obtain ⟨C, hC, hCn⟩ := hb q hq
    refine ⟨C * Real.exp (2 / ρ), fun n ↦ ?_⟩
    have hq' : q (((n ! : ℝ)⁻¹) • x ^ n) = (n ! : ℝ)⁻¹ * q (x ^ n) := by
      rw [RCLike.real_smul_eq_coe_smul (K := ℂ), map_smul_eq_mul]
      simp
    have h1 : q (x ^ n) ≤ C / ρ ^ n := by
      rw [le_div_iff₀' (pow_pos hρ n)]; exact hCn n
    have h2 := Real.pow_div_factorial_le_exp (2 / ρ) (by positivity) n
    have h3 : (2 / ρ) ^ n * (1 / 2) ^ n = 1 / ρ ^ n := by
      rw [← mul_pow, show 2 / ρ * (1 / 2) = 1 / ρ by field_simp, one_div_pow]
    calc q (((n ! : ℝ)⁻¹) • x ^ n) = (n ! : ℝ)⁻¹ * q (x ^ n) := hq'
      _ ≤ (n ! : ℝ)⁻¹ * (C / ρ ^ n) := by gcongr
      _ = C * (((2 / ρ) ^ n * (1 / 2) ^ n) / n !) := by rw [h3]; field_simp
      _ = C * ((2 / ρ) ^ n / n !) * (1 / 2) ^ n := by ring
      _ ≤ C * Real.exp (2 / ρ) * (1 / 2) ^ n := by gcongr
  obtain ⟨s, hs⟩ := hex
  exact hs.summable.hasSum

/-- `z ↦ exp(z x)` is given by its power series on every disc. -/
theorem hasPowerSeriesOnDisc_expSum (x : A) (r : ℝ) :
    HasPowerSeriesOnDisc (fun z : ℂ ↦ expSum (z • x)) (fun n ↦ ((n ! : ℝ)⁻¹) • x ^ n) 0 r := by
  intro z _
  convert hasSum_expSum (z • x) using 1
  · funext n
    simp only [smul_pow, RCLike.real_smul_eq_coe_smul (K := ℂ), smul_smul, mul_comm]
  · rw [zero_add]

/-- `d/dz exp(z x) = x exp(z x)`. -/
theorem hasCDerivAt_expSum (x : A) (z : ℂ) :
    HasCDerivAt (fun z : ℂ ↦ expSum (z • x)) z (x * expSum (z • x)) := by
  have hps := hasPowerSeriesOnDisc_expSum x (‖z‖ + 1)
  have hz : ‖z‖ < ‖z‖ + 1 := by linarith
  have key : HasSum (fun n : ℕ ↦ ((n : ℂ) * z ^ (n - 1)) • (((n ! : ℝ)⁻¹) • x ^ n))
      (x * expSum (z • x)) := by
    have h1 := (hps z hz).mul_left x
    rw [zero_add] at h1
    have h3 : HasSum (fun n : ℕ ↦ (fun m : ℕ ↦ ((m : ℂ) * z ^ (m - 1)) •
        (((m ! : ℝ)⁻¹) • x ^ m)) (n + 1)) (x * expSum (z • x)) := by
      convert h1 using 1
      funext n
      simp only [RCLike.real_smul_eq_coe_smul (K := ℂ), mul_smul_comm, smul_smul, ← pow_succ',
        Nat.add_sub_cancel]
      congr 1
      push_cast [Nat.factorial_succ]
      field_simp
    have h4 := hasSum_of_hasSum_succ (g := fun m : ℕ ↦ ((m : ℂ) * z ^ (m - 1)) •
        (((m ! : ℝ)⁻¹) • x ^ m)) h3
    simpa using h4
  have h := (hps.hasCDerivAt_iff hz).2 key
  rwa [zero_add] at h

/-- `d/dt exp(t x) = x exp(t x)`, for a real parameter. -/
theorem hasDirDerivAt_expSum_smul (x : A) (s : ℝ) :
    HasDirDerivAt (fun t : ℝ ↦ expSum (t • x)) s 1 (x * expSum (s • x)) := by
  have h := (hasCDerivAt_expSum x (s : ℂ)).hasDirDerivAt 1
  rw [one_smul] at h
  have e : ∀ t : ℝ, expSum (t • x) = expSum ((t : ℂ) • x) := fun t ↦ by
    rw [RCLike.real_smul_eq_coe_smul (K := ℂ)]; rfl
  rw [e s]
  unfold HasDirDerivAt at h ⊢
  beta_reduce at h
  refine h.congr fun t ↦ ?_
  have e1 : (s : ℂ) + t • (1 : ℂ) = ((s + t • (1 : ℝ) : ℝ) : ℂ) := by simp
  beta_reduce
  rw [e, e, e1]

/-- An element commuting with `x` commutes with `exp x`. -/
theorem Commute.expSum_right {x y : A} (h : Commute y x) : Commute y (expSum x) := by
  have h1 := (hasSum_expSum x).mul_left y
  have h2 := (hasSum_expSum x).mul_right y
  have e : (fun n : ℕ ↦ y * (((n ! : ℝ)⁻¹) • x ^ n)) = fun n ↦ (((n ! : ℝ)⁻¹) • x ^ n) * y := by
    funext n; rw [mul_smul_comm, smul_mul_assoc, (h.pow_right n).eq]
  rw [e] at h1
  exact h1.unique h2

/-- `exp 0 = 1`. -/
theorem expSum_zero : expSum (0 : A) = 1 := by
  have h := hasSum_expSum (0 : A)
  have h1 : HasSum (fun n : ℕ ↦ ((n ! : ℝ)⁻¹) • (0 : A) ^ n) 1 := by
    convert hasSum_single (α := A) 0 fun n hn ↦ ?_ using 1
    · simp
    · simp [zero_pow hn]
  exact h.unique h1

/-- A solution of `c' = z c` is `c(t) = exp(t z) c(0)`. -/
theorem expSum_neg_smul_mul_eq {z : A} {c : ℝ → A}
    (hc : ∀ s, HasDirDerivAt c s 1 (z * c s)) (t : ℝ) : expSum ((-t) • z) * c t = c 0 := by
  have hd : ∀ s, HasDirDerivAt (fun t : ℝ ↦ expSum (t • -z) * c t) s 1 0 := fun s ↦ by
    have h := (hasDirDerivAt_expSum_smul (-z) s).mul_curve (hc s)
    have hcomm : Commute z (expSum (s • -z)) :=
      Commute.expSum_right (((Commute.refl z).neg_right).smul_right s)
    convert h using 1
    rw [neg_mul, neg_mul, ← mul_assoc, hcomm.eq, neg_add_cancel]
  have h := eq_of_hasDirDerivAt_curve_zero hd t 0
  simp only [zero_smul, expSum_zero, one_mul] at h
  rw [← h, smul_neg, neg_smul]

/-- `exp(-x) exp(x) = 1`. -/
theorem expSum_neg_mul (x : A) : expSum (-x) * expSum x = 1 := by
  have h := expSum_neg_smul_mul_eq (z := x) (c := fun t : ℝ ↦ expSum (t • x))
    (fun s ↦ hasDirDerivAt_expSum_smul x s) 1
  simpa [expSum_zero] using h

/-- `exp x` is invertible. -/
theorem isUnit_expSum (x : A) : IsUnit (expSum x) :=
  ⟨⟨expSum x, expSum (-x), by simpa using expSum_neg_mul (-x), expSum_neg_mul x⟩, rfl⟩

/-- **`exp(x + y) = exp(x) exp(y)` for commuting `x`, `y`**. -/
theorem expSum_add {x y : A} (hxy : Commute x y) : expSum (x + y) = expSum x * expSum y := by
  have hc : ∀ s : ℝ, HasDirDerivAt (fun t : ℝ ↦ expSum (t • x) * expSum (t • y)) s 1
      ((x + y) * (expSum (s • x) * expSum (s • y))) := fun s ↦ by
    have h := (hasDirDerivAt_expSum_smul x s).mul_curve (hasDirDerivAt_expSum_smul y s)
    have hcomm : Commute y (expSum (s • x)) := Commute.expSum_right (hxy.symm.smul_right s)
    convert h using 1
    rw [add_mul, mul_assoc, ← mul_assoc y, hcomm.eq, mul_assoc]
  have h := expSum_neg_smul_mul_eq hc 1
  simp only [zero_smul, expSum_zero, one_mul, one_smul, neg_smul] at h
  have h1 : expSum (x + y) * (expSum (-(x + y)) * (expSum x * expSum y)) = expSum (x + y) := by
    rw [h, mul_one]
  rw [← mul_assoc] at h1
  have h2 := expSum_neg_mul (-(x + y))
  rw [neg_neg] at h2
  rwa [h2, one_mul, eq_comm] at h1

/-! ### The Cauchy integral formula and smoothness -/

variable (A) in
/-- The elements `x` with `1 - z x` invertible for `‖z‖ ≤ r`. -/
def resolventDom (r : ℝ) : Set A := {x : A | ∀ z : ℂ, ‖z‖ ≤ r → IsUnit (1 + z • -x)}

omit [MackeyComplete A] [T2Space A] [LocallyConvexSpace ℝ A] [Module ℝ A] [IsScalarTower ℝ ℂ A]
  [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] in
/-- `resolventDom A r` is open, by the tube lemma. -/
theorem isOpen_resolventDom (r : ℝ) : IsOpen (resolventDom A r) := by
  refine isOpen_iff_mem_nhds.2 fun x₀ hx₀ ↦ ?_
  have hn : IsOpen {p : ℂ × A | IsUnit (1 + p.1 • -p.2)} :=
    ContinuousInverseAlgebra.isOpen_units.preimage (by fun_prop)
  obtain ⟨u, v, -, hv, hu, hxv, huv⟩ := generalized_tube_lemma (isCompact_closedBall (0 : ℂ) r)
    (isCompact_singleton (x := x₀)) hn (fun p hp ↦ by
      obtain ⟨h1, h2⟩ := hp
      rw [mem_singleton_iff] at h2
      have h := hx₀ p.1 (by simpa [mem_closedBall, dist_eq_norm] using h1)
      rw [← h2] at h
      exact h)
  refine mem_of_superset (hv.mem_nhds (hxv rfl)) fun x hx z hz ↦ ?_
  exact huv (⟨hu (by simpa [mem_closedBall, dist_eq_norm] using hz), hx⟩ : (z, x) ∈ u ×ˢ v)

omit [MackeyComplete A] [T2Space A] [LocallyConvexSpace ℝ A] [ContinuousInverseAlgebra A]
  [IsTopologicalRing A] [ContinuousSMul ℂ A] [Module ℝ A] [IsScalarTower ℝ ℂ A]
  [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] [TopologicalSpace A] in
/-- For `x` in `resolventDom A r` and `‖ζ‖⁻¹ ≤ r`, `ζ - x` is invertible, with
`(ζ - x)⁻¹ = ζ⁻¹ (1 - ζ⁻¹ x)⁻¹`. -/
theorem isUnit_smul_one_sub {r : ℝ} {x : A} (hx : x ∈ resolventDom A r) {ζ : ℂ} (hζ : ζ ≠ 0)
    (hζr : ‖ζ‖⁻¹ ≤ r) : IsUnit (ζ • (1 : A) - x) ∧
      Ring.inverse (ζ • (1 : A) - x) = ζ⁻¹ • Ring.inverse (1 + ζ⁻¹ • -x) := by
  have hu : IsUnit (1 + ζ⁻¹ • -x) := hx ζ⁻¹ (by rwa [norm_inv])
  set w := Ring.inverse (1 + ζ⁻¹ • -x)
  have e : ζ • (1 : A) - x = ζ • (1 + ζ⁻¹ • -x) := by
    rw [smul_add, smul_smul, mul_inv_cancel₀ hζ, one_smul, sub_eq_add_neg]
  have h1 : (ζ • (1 : A) - x) * (ζ⁻¹ • w) = 1 := by
    rw [e, smul_mul_smul_comm, mul_inv_cancel₀ hζ, one_smul, Ring.mul_inverse_cancel _ hu]
  have h2 : (ζ⁻¹ • w) * (ζ • (1 : A) - x) = 1 := by
    rw [e, smul_mul_smul_comm, inv_mul_cancel₀ hζ, one_smul, Ring.inverse_mul_cancel _ hu]
  exact ⟨⟨⟨_, _, h1, h2⟩, rfl⟩, Ring.inverse_eq_of_mul_eq_one h1 h2⟩

/-- The integrand of the Cauchy integral formula `exp x = (2πi)⁻¹ ∮ e^ζ (ζ - x)⁻¹ dζ` over the
circle `ζ = R e^{it}`: the map `(x, t) ↦ e^ζ ζ (ζ - x)⁻¹`. -/
def expIntegrand (R : ℝ) (p : A × ℝ) : A :=
  (Complex.exp (R * Complex.exp (p.2 * Complex.I)) * (R * Complex.exp (p.2 * Complex.I))) •
    Ring.inverse ((R * Complex.exp (p.2 * Complex.I) : ℂ) • (1 : A) - p.1)

omit [MackeyComplete A] in
/-- The integrand `(x, t) ↦ e^ζ ζ (ζ - x)⁻¹`, `ζ = R e^{it}`, is smooth on
`resolventDom A r × ℝ` if `R⁻¹ ≤ r`. -/
theorem smoothMBOn_expIntegrand {R r : ℝ} (hR : 0 < R) (hRr : R⁻¹ ≤ r) :
    SmoothMBOn (expIntegrand (A := A) R) (resolventDom A r ×ˢ univ) := by
  intro k
  have hU : IsOpen (resolventDom A r ×ˢ (univ : Set ℝ)) :=
    (isOpen_resolventDom r).prod isOpen_univ
  let β : ℂ →ₗ[ℝ] A →ₗ[ℝ] A := LinearMap.mk₂ ℝ (fun a y ↦ a • y) add_smul
    (fun c a y ↦ smul_assoc c a y) smul_add (fun c a y ↦ smul_comm a c y)
  have hβ : Continuous fun p : ℂ × A ↦ β p.1 p.2 := continuous_smul
  have hsnd : ContDiffMBOn k (fun p : A × ℝ ↦ p.2) (resolventDom A r ×ˢ univ) :=
    (ContinuousLinearMap.snd ℝ A ℝ).contDiffMBOn k _
  have hfst : ContDiffMBOn k (fun p : A × ℝ ↦ p.1) (resolventDom A r ×ˢ univ) :=
    (ContinuousLinearMap.fst ℝ A ℝ).contDiffMBOn k _
  have hc0 : ContDiff ℝ k (fun t : ℝ ↦ (R : ℂ) * Complex.exp (t * Complex.I)) :=
    contDiff_const.mul
      (Complex.contDiff_exp.comp (Complex.ofRealCLM.contDiff.mul contDiff_const))
  have hζ0 : ContDiffMBOn k (fun t : ℝ ↦ (R : ℂ) * Complex.exp (t * Complex.I)) univ :=
    ContDiffOn.contDiffMBOn isOpen_univ hc0.contDiffOn
  have hw0 : ContDiffMBOn k (fun t : ℝ ↦ Complex.exp (R * Complex.exp (t * Complex.I)) *
      (R * Complex.exp (t * Complex.I))) univ :=
    ContDiffOn.contDiffMBOn isOpen_univ ((Complex.contDiff_exp.comp hc0).mul hc0).contDiffOn
  have hζ : ContDiffMBOn k (fun p : A × ℝ ↦ (R : ℂ) * Complex.exp (p.2 * Complex.I))
      (resolventDom A r ×ˢ univ) :=
    ContDiffMBOn.comp (g := fun t : ℝ ↦ (R : ℂ) * Complex.exp (t * Complex.I))
      (f := fun p : A × ℝ ↦ p.2) hU isOpen_univ hζ0 hsnd (mapsTo_univ _ _)
  have hw : ContDiffMBOn k (fun p : A × ℝ ↦ Complex.exp (R * Complex.exp (p.2 * Complex.I)) *
      (R * Complex.exp (p.2 * Complex.I))) (resolventDom A r ×ˢ univ) :=
    ContDiffMBOn.comp (g := fun t : ℝ ↦ Complex.exp (R * Complex.exp (t * Complex.I)) *
      (R * Complex.exp (t * Complex.I))) (f := fun p : A × ℝ ↦ p.2) hU isOpen_univ hw0 hsnd
      (mapsTo_univ _ _)
  have hg : ContDiffMBOn k (fun p : A × ℝ ↦
      β ((R : ℂ) * Complex.exp (p.2 * Complex.I)) (1 : A) - p.1) (resolventDom A r ×ˢ univ) :=
    (ContDiffMBOn.bilin β hβ hU hζ (contDiffMBOn_const k (1 : A) _)).sub hU hfst
  have hnorm : ∀ t : ℝ, ‖(R : ℂ) * Complex.exp (t * Complex.I)‖ = R := fun t ↦ by
    simp [Complex.norm_exp_ofReal_mul_I, abs_of_pos hR]
  have hinv : ContDiffMBOn k (fun p : A × ℝ ↦ Ring.inverse
      (β ((R : ℂ) * Complex.exp (p.2 * Complex.I)) (1 : A) - p.1)) (resolventDom A r ×ˢ univ) :=
    ContDiffMBOn.comp (g := (Ring.inverse : A → A)) (f := fun p : A × ℝ ↦
      β ((R : ℂ) * Complex.exp (p.2 * Complex.I)) (1 : A) - p.1) hU
      ContinuousInverseAlgebra.isOpen_units (contDiffMBOn_inverse k) hg
      fun p hp ↦ (isUnit_smul_one_sub hp.1
        (norm_ne_zero_iff.1 (by rw [hnorm]; exact hR.ne')) (by rw [hnorm]; exact hRr)).1
  exact ContDiffMBOn.bilin β hβ hU hw hinv

/-- **The Cauchy integral formula for the exponential**, as a weak integral:
`∫₀^{2π} e^ζ ζ (ζ - x)⁻¹ dt = 2π exp x`, `ζ = R e^{it}`, if `1 - z x` is invertible for
`‖z‖ ≤ r` and `R⁻¹ < r`. -/
theorem hasWeakIntegral_expIntegrand {R r : ℝ} (hR : 0 < R) (hRr : R⁻¹ < r) {x : A}
    (hx : x ∈ resolventDom A r) :
    HasWeakIntegral (fun t : ℝ ↦ expIntegrand R (x, t)) 0 (2 * π) ((2 * π) • expSum x) := by
  intro ψ
  let ℓ : A →L[ℂ] ℂ := StrongDual.extendRCLike ψ
  have hre : ∀ v, ψ v = (ℓ v).re := fun v ↦ by
    rw [← RCLike.re_to_complex]; exact (StrongDual.re_extendRCLike_apply ψ v).symm
  have hr : 0 < r := (inv_pos.2 hR).trans hRr
  have hps := hasPowerSeriesOnDisc_resolvent hr hx
  set c : ℕ → ℂ := fun n ↦ ℓ (x ^ n) with hc
  have hres : ∀ z : ℂ, ‖z‖ < r →
      HasSum (fun n ↦ z ^ n * c n) (ℓ (Ring.inverse (1 + z • -x))) := by
    intro z hz
    have h := (hps z hz).map ℓ ℓ.continuous
    rw [zero_add] at h
    convert h using 1
    funext n
    simp [c]
  set ζ : ℝ → ℂ := fun t ↦ R * Complex.exp (t * Complex.I) with hζ
  have hζn : ∀ t, ‖ζ t‖ = R := fun t ↦ by
    simp [ζ, Complex.norm_exp_ofReal_mul_I, abs_of_pos hR]
  have hζ0 : ∀ t, ζ t ≠ 0 := fun t ↦ norm_ne_zero_iff.1 (by rw [hζn]; exact hR.ne')
  set F : ℕ → ℝ → ℂ := fun n t ↦ (c n * (R⁻¹ : ℂ) ^ n) *
    (Complex.exp (-(n * (t * Complex.I))) * Complex.exp (0 + R * Complex.exp (t * Complex.I)))
    with hF
  have hlim : ∀ t, HasSum (fun n ↦ F n t) (ℓ (expIntegrand R (x, t))) := by
    intro t
    have h1 := hres (ζ t)⁻¹ (by rw [norm_inv, hζn]; exact hRr)
    have h2 := (isUnit_smul_one_sub hx (hζ0 t) (by rw [hζn]; exact hRr.le)).2
    have h3 : ℓ (expIntegrand R (x, t)) =
        Complex.exp (ζ t) * ℓ (Ring.inverse (1 + (ζ t)⁻¹ • -x)) := by
      change ℓ ((Complex.exp (ζ t) * ζ t) • Ring.inverse (ζ t • (1 : A) - x)) = _
      rw [h2, map_smul, map_smul, smul_eq_mul, smul_eq_mul, mul_assoc, ← mul_assoc (ζ t),
        mul_inv_cancel₀ (hζ0 t), one_mul]
    rw [h3]
    convert h1.mul_left (Complex.exp (ζ t)) using 1
    funext n
    simp only [F, ζ, zero_add]
    have e : ((R : ℂ) * Complex.exp (t * Complex.I))⁻¹ ^ n =
        (R⁻¹ : ℂ) ^ n * Complex.exp (-(n * (t * Complex.I))) := by
      rw [mul_inv, mul_pow, ← Complex.exp_neg, ← Complex.exp_nat_mul]
      congr 2
      ring
    rw [e]
    ring
  have hint : ∀ n, ∫ t in (0 : ℝ)..2 * π, F n t = 2 * π * (c n * ((n ! : ℂ)⁻¹)) := by
    intro n
    have h := integral_exp_mul_eq_coeff (g := Complex.exp) (c := fun n ↦ ((n ! : ℂ)⁻¹))
      (x := 0) (r := R + 1) hR (by linarith) (fun z _ ↦ by
        rw [zero_add]
        have h := NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℂ) z
        rw [← Complex.exp_eq_exp_ℂ] at h
        simpa [div_eq_mul_inv] using h) n
    simp only [F]
    rw [intervalIntegral.integral_const_mul, h]
    have hRn : (R⁻¹ : ℂ) ^ n * (R : ℂ) ^ n = 1 := by
      rw [← mul_pow, inv_mul_cancel₀ (by exact_mod_cast hR.ne'), one_pow]
    linear_combination (2 * π * c n * (n ! : ℂ)⁻¹) * hRn
  have hsum : Summable fun n ↦ ‖c n‖ * R⁻¹ ^ n := by
    have h := summable_norm_iff.2 (hres (R⁻¹ : ℂ) (by
      rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR]; exact hRr)).summable
    convert h using 1
    funext n
    simp [mul_comm, abs_of_pos hR]
  have hcontF : ∀ n, Continuous (F n) := fun n ↦ by simp only [F]; fun_prop
  have hds := intervalIntegral.hasSum_integral_of_dominated_convergence
    (μ := MeasureTheory.volume) (a := 0) (b := 2 * π) (F := F)
    (f := fun t ↦ ℓ (expIntegrand R (x, t))) (fun n _ ↦ ‖c n‖ * R⁻¹ ^ n * Real.exp R)
    (fun n ↦ (hcontF n).aestronglyMeasurable)
    (fun n ↦ Eventually.of_forall fun t _ ↦ by
      have e1 : ‖Complex.exp (-(n * (t * Complex.I)))‖ = 1 := by
        rw [show -((n : ℂ) * (t * Complex.I)) = ((-(n * t) : ℝ) : ℂ) * Complex.I by
          push_cast; ring]
        exact Complex.norm_exp_ofReal_mul_I _
      have e2 : ‖Complex.exp (0 + R * Complex.exp (t * Complex.I))‖ ≤ Real.exp R := by
        rw [zero_add]
        refine (Complex.norm_exp_le_exp_norm _).trans ?_
        rw [show ‖(R : ℂ) * Complex.exp (t * Complex.I)‖ = R from hζn t]
      simp only [F, norm_mul, norm_pow, norm_inv, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hR, e1, one_mul]
      gcongr)
    (Eventually.of_forall fun t _ ↦ hsum.mul_right _)
    intervalIntegrable_const
    (Eventually.of_forall fun t _ ↦ hlim t)
  have hval : HasSum (fun n ↦ 2 * π * (c n * ((n ! : ℂ)⁻¹))) (2 * π * ℓ (expSum x)) := by
    have h := ((hasSum_expSum x).map ℓ ℓ.continuous).mul_left (2 * π : ℂ)
    convert h using 1
    funext n
    simp [c, RCLike.real_smul_eq_coe_smul (K := ℂ), mul_comm]
  have hI : ∫ t in (0 : ℝ)..2 * π, ℓ (expIntegrand R (x, t)) = 2 * π * ℓ (expSum x) := by
    have h := hds
    simp only [hint] at h
    exact h.unique hval
  have hcont : Continuous fun t : ℝ ↦ ℓ (expIntegrand R (x, t)) :=
    ℓ.continuous.comp ((smoothMBOn_expIntegrand hR hRr.le 0).continuousOn.comp_continuous
      (by fun_prop) fun t ↦ ⟨hx, mem_univ _⟩)
  have hint2 : ∫ t in (0 : ℝ)..2 * π, (ℓ (expIntegrand R (x, t))).re =
      (∫ t in (0 : ℝ)..2 * π, ℓ (expIntegrand R (x, t))).re := by
    have h := ContinuousLinearMap.intervalIntegral_comp_comm Complex.reCLM
      (hcont.intervalIntegrable (μ := MeasureTheory.volume) 0 (2 * π))
    simpa using h
  simp only [hre]
  rw [hint2, hI]
  simp [RCLike.real_smul_eq_coe_smul (K := ℂ)]

/-- **The exponential function of a Mackey complete complex continuous inverse algebra is
smooth**. -/
theorem smoothMBOn_expSum : SmoothMBOn (expSum : A → A) univ := by
  intro k
  refine ContDiffMBOn.of_local isOpen_univ fun x₀ _ ↦ ?_
  obtain ⟨r, hr, hx₀⟩ := exists_radius_resolvent x₀
  refine ⟨resolventDom A r, isOpen_resolventDom r, hx₀, ?_⟩
  rw [univ_inter]
  have hR : (0 : ℝ) < 2 / r := by positivity
  have hRr : (2 / r)⁻¹ < r := by rw [inv_div]; linarith
  have hs := (SmoothMBOn.smoothMBOn_weakIntegral (a := 0) (b := 2 * π) isOpen_univ
    (by positivity) (subset_univ _) (isOpen_resolventDom r)
    (smoothMBOn_expIntegrand (A := A) hR hRr.le)) k
  have hs' := hs.const_smul (isOpen_resolventDom r) (2 * π)⁻¹
  refine ContDiffMBOn.congr_of_isOpen (isOpen_resolventDom r) (fun x hx ↦ ?_) hs'
  rw [(hasWeakIntegral_expIntegrand hR hRr hx).weakIntegral_eq, smul_smul,
    inv_mul_cancel₀ (by positivity), one_smul]

/-! ### Analyticity -/

omit [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] [IsScalarTower ℂ A A] [SMulCommClass ℂ A A]
  [ContinuousInverseAlgebra A] [MackeyComplete A] in
/-- Weak integrals commute with complex scalars, also when they do not exist (junk value
`0`). -/
theorem weakIntegral_complex_smul (γ : ℝ → A) (a b : ℝ) (c : ℂ) :
    weakIntegral (fun t ↦ c • γ t) a b = c • weakIntegral γ a b := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp only [zero_smul]
    exact (show HasWeakIntegral (fun _ : ℝ ↦ (0 : A)) a b 0 from fun ψ ↦ by simp).weakIntegral_eq
  let L : ℂ → A →L[ℝ] A := fun c ↦
    { toFun := fun v ↦ c • v
      map_add' := smul_add c
      map_smul' := fun r v ↦ smul_comm c r v
      cont := continuous_const_smul c }
  by_cases h : ∃ y, HasWeakIntegral γ a b y
  · obtain ⟨y, hy⟩ := h
    rw [hy.weakIntegral_eq]
    exact (hy.map (L c)).weakIntegral_eq
  · have h' : ¬ ∃ y, HasWeakIntegral (fun t ↦ c • γ t) a b y := fun ⟨y, hy⟩ ↦ h ⟨c⁻¹ • y, by
      have h1 := hy.map (L c⁻¹)
      simpa [L, smul_smul, inv_mul_cancel₀ hc] using h1⟩
    simp only [weakIntegral, dite_false, h, h', smul_zero]

omit [MackeyComplete A] [LocallyConvexSpace ℝ A] in
/-- The partial differential of the integrand in `x` is complex linear. -/
theorem dMB_expIntegrand_smul {R r : ℝ} (hR : 0 < R) (hRr : R⁻¹ ≤ r) {x : A}
    (hx : x ∈ resolventDom A r) (t : ℝ) (c : ℂ) (h : A) :
    dMB (expIntegrand R) ((x, t), (c • h, 0)) = c • dMB (expIntegrand R) ((x, t), (h, 0)) := by
  set ζ : ℂ := R * Complex.exp (t * Complex.I) with hζ
  set W : ℂ := Complex.exp ζ * ζ with hW
  have hn : ‖ζ‖ = R := by simp [ζ, Complex.norm_exp_ofReal_mul_I, abs_of_pos hR]
  have hu : IsUnit (ζ • (1 : A) - x) := (isUnit_smul_one_sub hx
    (norm_ne_zero_iff.1 (by rw [hn]; exact hR.ne')) (by rw [hn]; exact hRr)).1
  set gi : A := Ring.inverse (ζ • (1 : A) - x) with hgi
  have key : ∀ v : A, HasDirDerivAt (expIntegrand R) (x, t) (v, 0) (W • (gi * v * gi)) := by
    intro v
    have h1 := hasDirDerivAt_inverse hu (-v)
    unfold HasDirDerivAt at h1 ⊢
    have h2 := h1.const_smul W
    have e : W • -(gi * -v * gi) = W • (gi * v * gi) := by
      rw [mul_neg, neg_mul, neg_neg]
    rw [e] at h2
    refine h2.congr fun s ↦ ?_
    have e1 : (x, t) + s • (v, (0 : ℝ)) = (x + s • v, t) := by simp
    have e2 : ζ • (1 : A) - (x + s • v) = ζ • (1 : A) - x + s • -v := by
      rw [smul_neg]; abel
    rw [e1]
    change _ = s⁻¹ • (W • Ring.inverse (ζ • (1 : A) - (x + s • v)) - W • gi)
    rw [e2, ← smul_sub, smul_comm]
  rw [(key _).dMB_eq, (key _).dMB_eq, mul_smul_comm, smul_mul_assoc, smul_comm]

/-- **The exponential function of a Mackey complete complex continuous inverse algebra is
complex analytic** ([GN26, Example 5.6.9]): it is smooth, and its differentials are complex
linear, by differentiation under the integral sign in the Cauchy integral formula. -/
theorem complexAnalyticOn_expSum : ComplexAnalyticOn (expSum : A → A) univ := by
  refine (complexAnalyticOn_iff_holomorphicOn isOpen_univ).2
    ⟨smoothMBOn_expSum, fun x₀ _ c h ↦ ?_⟩
  obtain ⟨r, hr, hx₀⟩ := exists_radius_resolvent x₀
  have hx₀' : x₀ ∈ resolventDom A r := hx₀
  have hR : (0 : ℝ) < 2 / r := by positivity
  have hRr : (2 / r)⁻¹ < r := by rw [inv_div]; linarith
  have hπ : (0 : ℝ) ≤ 2 * π := by positivity
  set G : A → A := fun x ↦ weakIntegral (fun t ↦ expIntegrand (2 / r) (x, t)) 0 (2 * π) with hG
  have hF : ContDiffMBOn 2 (expIntegrand (A := A) (2 / r)) (resolventDom A r ×ˢ univ) :=
    smoothMBOn_expIntegrand hR hRr.le 2
  have hGs : ContDiffMBOn 1 G (resolventDom A r) :=
    (SmoothMBOn.smoothMBOn_weakIntegral (a := 0) (b := 2 * π) isOpen_univ hπ (subset_univ _)
      (isOpen_resolventDom r) (smoothMBOn_expIntegrand (A := A) hR hRr.le)) 1
  have hd : ∀ v : A, dMB expSum (x₀, v) = (2 * π)⁻¹ • weakIntegral
      (fun t ↦ dMB (expIntegrand (2 / r)) ((x₀, t), (v, 0))) 0 (2 * π) := by
    intro v
    have h1 : HasDirDerivAt G x₀ v (dMB G (x₀, v)) := hGs.2.1 x₀ hx₀' v
    have h2 := h1.const_smul (2 * π)⁻¹
    have h3 : HasDirDerivAt expSum x₀ v ((2 * π)⁻¹ • dMB G (x₀, v)) :=
      h2.congr_of_eventuallyEq (eventuallyEq_of_mem ((isOpen_resolventDom r).mem_nhds hx₀')
        fun x hx ↦ by
          change (2 * π)⁻¹ • G x = expSum x
          simp only [hG]
          rw [(hasWeakIntegral_expIntegrand hR hRr hx).weakIntegral_eq, smul_smul,
            inv_mul_cancel₀ (by positivity), one_smul])
    rw [h3.dMB_eq, ContDiffMBOn.dMB_weakIntegral_of_mackey isOpen_univ hπ (subset_univ _)
      (isOpen_resolventDom r) hF hx₀' v]
  rw [hd, hd]
  simp only [dMB_expIntegrand_smul hR hRr.le hx₀']
  rw [weakIntegral_complex_smul, smul_comm]

end ComplexCIA

end Complex

/-! ### Real continuous inverse algebras -/

section Real

variable {A : Type u} [Ring A] [Module ℝ A] [IsScalarTower ℝ A A] [SMulCommClass ℝ A A]
  [TopologicalSpace A] [IsTopologicalRing A] [ContinuousSMul ℝ A] [LocallyConvexSpace ℝ A]
  [T2Space A] [ContinuousInverseAlgebra A] [MackeyComplete A]

open Complexification

omit [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] [LocallyConvexSpace ℝ A] [T2Space A]
  [ContinuousInverseAlgebra A] [MackeyComplete A] [IsTopologicalRing A] [ContinuousSMul ℝ A] in
/-- The inclusion `A → A_ℂ` commutes with powers. -/
theorem Complexification.ofReal_pow (x : A) (n : ℕ) :
    (ofReal (x ^ n) : Complexification A) = ofReal x ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero]; exact ofRealₗ_one
  | succ n ih => rw [pow_succ, pow_succ, ← ih]; exact ofRealₗ_mul _ _

/-- **The exponential series converges** in a Mackey complete continuous inverse algebra
([GN26, Example 5.6.9]). -/
theorem hasSum_expSum (x : A) : HasSum (fun n : ℕ ↦ ((n ! : ℝ)⁻¹) • x ^ n) (expSum x) := by
  have h := (ComplexCIA.hasSum_expSum (ofReal x : Complexification A)).map reCLM
    reCLM.continuous
  have e : (reCLM ∘ fun n : ℕ ↦ ((n ! : ℝ)⁻¹) • (ofReal x : Complexification A) ^ n) =
      fun n ↦ ((n ! : ℝ)⁻¹) • x ^ n := by
    funext n
    simp only [comp_apply, map_smul, ← ofReal_pow]
    rfl
  rw [e] at h
  exact h.summable.hasSum

/-- The exponential of `A_ℂ` extends the exponential of `A`. -/
theorem ofReal_expSum (x : A) :
    (ofReal (expSum x) : Complexification A) = expSum (ofReal x : Complexification A) := by
  have h := (hasSum_expSum x).map (ofReal : A →L[ℝ] Complexification A)
    (ofReal : A →L[ℝ] Complexification A).continuous
  refine h.unique ?_
  convert ComplexCIA.hasSum_expSum (ofReal x : Complexification A) using 1
  funext n
  simp only [comp_apply, map_smul, ofReal_pow]

/-- `exp 0 = 1`. -/
theorem expSum_zero : expSum (0 : A) = 1 := by
  apply ofReal_injective
  rw [ofReal_expSum, map_zero, ComplexCIA.expSum_zero]
  exact ofRealₗ_one.symm

/-- **`exp(x + y) = exp(x) exp(y)` for commuting `x`, `y`**. -/
theorem expSum_add {x y : A} (hxy : Commute x y) : expSum (x + y) = expSum x * expSum y := by
  apply ofReal_injective
  have hc : Commute (ofReal x : Complexification A) (ofReal y) :=
    (ofRealₗ_mul x y).symm.trans ((congrArg ofRealₗ hxy.eq).trans (ofRealₗ_mul y x))
  rw [ofReal_expSum, map_add, ComplexCIA.expSum_add hc, ← ofReal_expSum, ← ofReal_expSum]
  exact (ofRealₗ_mul _ _).symm

/-- `exp(-x) exp(x) = 1`. -/
theorem expSum_neg_mul (x : A) : expSum (-x) * expSum x = 1 := by
  rw [← expSum_add ((Commute.refl x).neg_left), neg_add_cancel, expSum_zero]

/-- `exp x` is invertible. -/
theorem isUnit_expSum (x : A) : IsUnit (expSum x) :=
  ⟨⟨expSum x, expSum (-x), by simpa using expSum_neg_mul (-x), expSum_neg_mul x⟩, rfl⟩

/-- **The exponential function of a Mackey complete continuous inverse algebra is smooth**
([GN26, Example 5.6.9]). -/
theorem smoothMBOn_expSum : SmoothMBOn (expSum : A → A) univ := fun k ↦ by
  have h1 : ContDiffMBOn k (fun x : A ↦ expSum (ofReal x : Complexification A)) univ :=
    ContDiffMBOn.comp (g := (expSum : Complexification A → Complexification A))
      (f := (ofReal : A → Complexification A)) isOpen_univ isOpen_univ
      (ComplexCIA.smoothMBOn_expSum k)
      ((ofReal : A →L[ℝ] Complexification A).contDiffMBOn k univ) (mapsTo_univ _ _)
  have h2 : ContDiffMBOn k (fun x : A ↦ reCLM (expSum (ofReal x : Complexification A))) univ :=
    ContDiffMBOn.comp (g := (reCLM : Complexification A → A))
      (f := fun x : A ↦ expSum (ofReal x : Complexification A)) isOpen_univ isOpen_univ
      ((reCLM : Complexification A →L[ℝ] A).contDiffMBOn k univ) h1 (mapsTo_univ _ _)
  refine ContDiffMBOn.congr_of_isOpen isOpen_univ (fun x _ ↦ ?_) h2
  rw [← ofReal_expSum]
  rfl

/-- `d/dt exp(t x) = x exp(t x)`. -/
theorem hasDirDerivAt_expSum_smul (x : A) (s : ℝ) :
    HasDirDerivAt (fun t : ℝ ↦ expSum (t • x)) s 1 (x * expSum (s • x)) := by
  have h := ComplexCIA.hasDirDerivAt_expSum_smul (ofReal x : Complexification A) s
  unfold HasDirDerivAt at h ⊢
  have h' := ((reCLM : Complexification A →L[ℝ] A).continuous.tendsto _).comp h
  have e : ∀ t : ℝ, expSum (t • (ofReal x : Complexification A)) = ofReal (expSum (t • x)) :=
    fun t ↦ by rw [ofReal_expSum, map_smul]
  have e2 : reCLM ((ofReal x : Complexification A) * expSum (s • (ofReal x : Complexification A)))
      = x * expSum (s • x) := by
    rw [e]
    exact congrArg re (ofRealₗ_mul x (expSum (s • x))).symm
  rw [e2] at h'
  refine h'.congr fun t ↦ ?_
  change reCLM (t⁻¹ • (expSum ((s + t • (1 : ℝ)) • (ofReal x : Complexification A)) -
    expSum (s • (ofReal x : Complexification A)))) = _
  rw [e, e, ← map_sub, ← map_smul]
  rfl

/-- `d exp(0) = id`. -/
theorem hasDirDerivAt_expSum_zero (x : A) : HasDirDerivAt (expSum : A → A) 0 x x := by
  have h := hasDirDerivAt_expSum_smul x 0
  unfold HasDirDerivAt at h ⊢
  simpa [expSum_zero] using h

/-- **The exponential function of a Mackey complete continuous inverse algebra is real
analytic** ([GN26, Example 5.6.9]): the exponential of `A_ℂ` is a complex analytic
extension. -/
theorem realAnalyticOn_expSum : RealAnalyticOn (expSum : A → A) univ :=
  ⟨univ, isOpen_univ, expSum, ComplexCIA.complexAnalyticOn_expSum, fun x _ ↦
    ⟨mem_univ _, (ofReal_expSum x).symm⟩⟩

end Real

end LocallyConvex.Analysis
