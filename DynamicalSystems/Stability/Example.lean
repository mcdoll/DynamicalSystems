/-
Copyright (c) 2026 Moritz Doll. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Doll
-/
module

public import DynamicalSystems.Stability.LaSalle
public import DynamicalSystems.Stability.Lyapunov
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.InnerProductSpace.Positive

/-! # Stability of the system `d/dt x = r x`

In this file we prove that the system `d/dt x = r x` is asymptotically stable using
Lyapunov's theorem and LaSalle's invariance principle.

The Lyapunov function is `x ↦ x ^ 2` and it is decreasing if `r ≤ 0` and it is strictly
decreasing if `r < 0`. Hence, if `r < 0` the fixed point `x = 0` is asymptotically stable.

While it is easy to deduce this from the explicit solution operator `Φ t x = x * e ^ (r * t)`, we
will prove the theorem using Lyapunov's theorem and LaSalle's theorem as a test that these results
are usable. -/

@[expose] public noncomputable section

variable {𝕜 E 𝔸 : Type*} {r : ℝ}

section ExponentialFlow

variable [RCLike 𝕜] [NormedAddCommGroup E] [CompleteSpace E]

section NormedSpace

variable [NormedSpace 𝕜 E]

/-- The exponential map of a continuous linear map as a flow. -/
def ContinuousLinearMap.expFlow (A : E →L[𝕜] E) : Flow 𝕜 E where
  toFun t x := NormedSpace.exp (t • A) x
  cont' := by
    have : NormedAlgebra ℚ (E →L[𝕜] E) := by
      apply NormedAlgebra.restrictScalars (𝕜' := 𝕜)
    fun_prop
  map_add' t t' := by
    intro x
    rw [add_smul]
    have : NormedAlgebra ℚ (E →L[𝕜] E) := by
      apply NormedAlgebra.restrictScalars (𝕜' := 𝕜)
    rw [NormedSpace.exp_add_of_commute, ContinuousLinearMap.mul_def]
    · simp
    · exact (Commute.smul_right rfl t').smul_left t
  map_zero' := by
    intro x
    simp

variable {A : E →L[𝕜] E}

@[simp]
theorem expFlow_apply (t : 𝕜) (x : E) : A.expFlow t x = NormedSpace.exp (t • A) x := rfl

@[fun_prop]
theorem differentiable_expFlow (x : E) : Differentiable 𝕜 (A.expFlow · x) := by
  fun_prop [ContinuousLinearMap.expFlow]

theorem deriv_expFlow (x : E) : deriv (A.expFlow · x) 0 = A x := by
  simp only [expFlow_apply]
  rw [deriv_clm_apply (by fun_prop) (by fun_prop)]
  simp only [zero_smul, NormedSpace.exp_zero, deriv_const', one_apply_eq_self, add_zero]
  congr
  refine HasDerivAt.deriv ?_
  convert! hasDerivAt_exp_smul_const A (0 : 𝕜)
  simp

end NormedSpace

section InnerProductSpace

variable [InnerProductSpace ℝ E]

variable {A : E →L[ℝ] E}

attribute [fun_prop] differentiable_inner

/-- The quadratic energy `x ↦ ⟪P x, x⟫` is a Lyapunov function for `d/dt x = A x` if
`P` is symmetric, the energy is nonnegative, and `⟪P (A x), x⟫ ≤ 0` for every `x`. -/
theorem isLyapunov_weighted_inner_expFlow {P : E →L[ℝ] E}
    (hP : (P : E →ₗ[ℝ] E).IsSymmetric) (hP_nonneg : ∀ x, 0 ≤ inner ℝ (P x) x)
    (hA : ∀ x, inner ℝ (P (A x)) x ≤ 0) :
    IsLyapunov (fun x ↦ inner ℝ (P x) x) A.expFlow := by
  apply Flow.isLyapunov (by fun_prop) hP_nonneg (by fun_prop)
  intro x
  rw [deriv_expFlow, fderiv_inner_apply ℝ (by fun_prop) (by fun_prop)]
  simp only [ContinuousLinearMap.fderiv, fderiv_fun_id, ContinuousLinearMap.id_apply]
  have h_sym : inner ℝ (P x) (A x) = inner ℝ x (P (A x)) := by
    simpa only [ContinuousLinearMap.coe_coe] using hP x (A x)
  rw [h_sym, real_inner_comm (P (A x)) x]
  exact add_nonpos (hA x) (hA x)

/-- The function `x ↦ ⟪x, x⟫` is a Lyapunov function for the system `d/dt x = (-A) • x`. -/
theorem isLyapunov_inner_expFlow (hA : A.IsPositive) :
    IsLyapunov (fun x : E ↦ inner ℝ x x) ((-A).expFlow) := by
  have h := isLyapunov_weighted_inner_expFlow (A := -A) (P := .id ℝ E)
    LinearMap.IsSymmetric.id (fun _ ↦ real_inner_self_nonneg) (fun x ↦ by
      simpa only [ContinuousLinearMap.id_apply, neg_apply, inner_neg_left,
        neg_nonpos] using hA.inner_nonneg_left x)
  simpa only [ContinuousLinearMap.id_apply] using h

open scoped Topology

variable [ProperSpace E]

/-- A coercive symmetric quadratic energy with nonpositive orbital derivative certifies stability
of the origin of `d/dt x = A x`. -/
theorem isStableOn_expFlow_of_weighted_inner {P : E →L[ℝ] E}
    (hP : (P : E →ₗ[ℝ] E).IsSymmetric) (hP_coercive : IsCoercive (innerSL ℝ ∘L P))
    (hA : ∀ x, inner ℝ (P (A x)) x ≤ 0) : (𝓝 0).IsStableOn A.expFlow (Set.Ici 0) := by
  obtain ⟨C, hC, h_bound⟩ := hP_coercive
  have h_norm (x : E) : C * ‖x‖ ^ 2 ≤ inner ℝ (P x) x := by
    simpa [pow_two, mul_assoc, innerSL_apply_apply ℝ] using h_bound x
  have h_lya := isLyapunov_weighted_inner_expFlow hP
    (fun x ↦ (mul_nonneg hC.le (sq_nonneg _)).trans (h_norm x)) hA
  refine h_lya.isStableOn_nhds ?_ (by simp) zero_lt_one ?_
  · intro x
    constructor
    · intro hx
      by_contra hne
      exact (ne_of_gt ((mul_pos hC (pow_pos (norm_pos_iff.mpr hne) 2)).trans_le (h_norm x))) hx
    · rintro rfl
      simp
  · refine (isCompact_closedBall (0 : E) (Real.sqrt (1 / C))).of_isClosed_subset
      (isClosed_le h_lya.cont continuous_const) ?_
    intro x (hx : inner ℝ (P x) x ≤ 1)
    rw [Metric.mem_closedBall, dist_zero_right, Real.le_sqrt (norm_nonneg _) (by positivity)]
    exact (le_div_iff₀ hC).mpr (by simpa only [mul_comm] using (h_norm x).trans hx)

/-- The origin is stable under the forward flow of `d/dt x = r x` -/
theorem isStableOn_expFlow (hA : A.IsPositive) : (𝓝 0).IsStableOn (-A).expFlow (Set.Ici 0) := by
  refine isStableOn_expFlow_of_weighted_inner (A := -A) (P := .id ℝ E)
    LinearMap.IsSymmetric.id ?_ ?_
  · refine ⟨1, zero_lt_one, fun x ↦ ?_⟩
    change 1 * ‖x‖ * ‖x‖ ≤ inner ℝ x x
    rw [one_mul, real_inner_self_eq_norm_mul_norm]
  · intro x
    simpa only [ContinuousLinearMap.id_apply, neg_apply, inner_neg_left,
      neg_nonpos] using hA.inner_nonneg_left x

end InnerProductSpace

end ExponentialFlow

variable (r) in
/-- The flow of the vector field `x ↦ r • x`. -/
def smulFlow : Flow ℝ ℝ := (r • ContinuousLinearMap.id ℝ ℝ).expFlow

@[simp]
theorem deriv_smulFlow {x : ℝ} : deriv (smulFlow r · x) 0 = r * x := by
  rw [smulFlow, deriv_expFlow]
  simp

/-- The function `x ↦ x ^ 2` is a Lyapunov function for the system `d/dt x = (-r) • x`. -/
theorem isLyapunov_sq_smulFlow (hr : 0 ≤ r) : IsLyapunov (fun x : ℝ ↦ x ^ 2) (smulFlow (-r)) := by
  apply Flow.isLyapunov (by fun_prop) (fun x ↦ by positivity) (by fun_prop)
  intro x
  simp
  ring_nf
  positivity

open scoped Topology
open Filter

/-- The origin is stable under the forward flow of `d/dt x = r x` -/
theorem isStableOn_smulFlow (hr : 0 ≤ r) : (𝓝 0).IsStableOn (smulFlow (-r)) (Set.Ici 0) := by
  apply (isLyapunov_sq_smulFlow hr).isStableOn_nhds (by simp) (by simp) zero_lt_one
  simp only [sq_le_one_iff_abs_le_one]
  apply Metric.isCompact_of_isClosed_isBounded
  · exact isClosed_le (by fun_prop) (by fun_prop)
  · exact Metric.isBounded_of_abs_le 1

/-- The origin is globally asymptotic stable under the forward flow of `d/dt x = r x` -/
theorem tendsto_smulFlow (hr : 0 < r) (x : ℝ) : Tendsto (smulFlow (-r) · x) atTop (𝓝 0) := by
  apply (isLyapunov_sq_smulFlow hr.le).tendsto_of_fderiv_neg (isCompact_closedBall 0 ‖x‖)
  · intro y hy
    simp [sq_le_sq.mp hy]
  · fun_prop
  · fun_prop
  · intro y hy h
    simp
    ring_nf
    positivity
