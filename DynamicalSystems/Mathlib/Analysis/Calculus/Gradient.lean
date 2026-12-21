/-
Copyright (c) 2026 Moritz Doll. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Doll
-/
module

public import Mathlib.Analysis.Calculus.Gradient.Basic

import Mathlib.Analysis.Calculus.FDeriv.Mul

/-! # Additional theorems for gradients

In this file, we prove missing lemmas about the gradient.
-/

@[expose] public section

open InnerProductSpace Function Set

open scoped ComplexConjugate Topology Gradient

noncomputable section

variable {𝕜 F : Type*} [RCLike 𝕜]
variable [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]
variable {f g : F → 𝕜} {f' x y : F} {c : 𝕜}

@[to_fun gradient_fun_add]
theorem gradient_add (hf : DifferentiableAt 𝕜 f x) (hg : DifferentiableAt 𝕜 g x) :
    ∇ (f + g) x = ∇ f x + ∇ g x := by
  simp [gradient, fderiv_add hf hg]

@[to_fun gradient_fun_sub]
theorem gradient_sub (hf : DifferentiableAt 𝕜 f x) (hg : DifferentiableAt 𝕜 g x) :
    ∇ (f - g) x = ∇ f x - ∇ g x := by
  simp [gradient, fderiv_sub hf hg]

theorem gradient_const_mul (hf : DifferentiableAt 𝕜 f x) :
    ∇ (fun x ↦ c * f x) x = (starRingEnd 𝕜) c • ∇ f x := by
  simp [gradient, fderiv_const_mul hf, LinearIsometryEquiv.map_smulₛₗ]
