/-
Copyright (c) 2026 Moritz Doll. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Doll
-/
module

public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous

import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # Differentiability of absolutely continuous functions

We prove that a function that is absolutely continuous and whose derivative is continuous is
differentiable.

-/

public section

variable {f : ℝ → ℝ} {a b : ℝ}

/-- The integral of a continuous function is differentiable on a real set `s`. -/
theorem differentiable_integral_of_continuous' (hcont : Continuous f) :
    Differentiable ℝ (fun u => ∫ x in a..u, f x) := fun _ ↦
  (intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable _ _)
    hcont.aestronglyMeasurable.stronglyMeasurableAtFilter (by fun_prop)).differentiableAt

attribute [fun_prop] HasDerivWithinAt.differentiableWithinAt
attribute [fun_prop] StronglyMeasurableAtFilter ContinuousOn.stronglyMeasurableAtFilter_nhdsWithin

@[fun_prop]
theorem differentiableOn_intervalIntegral (hf : ContinuousOn f (Set.uIcc a b)) :
    DifferentiableOn ℝ (fun y ↦ ∫ (s : ℝ) in a..y, f s) (Set.uIcc a b) := by
  intro t ht
  suffices HasDerivWithinAt (fun y ↦ ∫ (s : ℝ) in a..y, f s) (f t) (Set.uIcc a b) t by fun_prop
  have : Fact (t ∈ Set.uIcc a b) := ⟨ht⟩
  apply intervalIntegral.integral_hasDerivWithinAt_right _ _ (hf t ht)
  · exact (hf.mono (Set.uIcc_subset_uIcc_left ht)).intervalIntegrable
  · fun_prop (disch := measurability)

@[fun_prop]
theorem AbsolutelyContinuousOnInterval.differentiableOn_of_continuousOn_deriv
    (hf : AbsolutelyContinuousOnInterval f a b) (hf' : ContinuousOn (deriv f) (Set.uIcc a b)) :
    DifferentiableOn ℝ f (Set.uIcc a b) := by
  have : ∀ t ∈ Set.uIcc a b, f t = f a + ∫ s in a..t, deriv f s := by
    intro t ht
    calc
      _ = f a + (f t - f a) := by ring
      _ = _ := by
        rw [(hf.mono <| Set.uIcc_subset_uIcc_left ht).integral_deriv_eq_sub]
  have hG : DifferentiableOn ℝ (fun t ↦ f a + ∫ s in a..t, deriv f s) (Set.uIcc a b) := by fun_prop
  exact hG.congr this
