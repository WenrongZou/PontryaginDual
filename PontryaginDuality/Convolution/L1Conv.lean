/-
Copyright (c) 2026 Wenrong Zou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wenrong Zou
-/
module

public import Mathlib.Algebra.Module.TransferInstance
public import Mathlib.MeasureTheory.Function.LpSpace.Complete

/-!
# The type synonym `L1Conv` for the convolution algebra `L¹(G)`

`MeasureTheory.L1Conv E μ` is a type synonym for `Lp E 1 μ`. In
`PontryaginDuality.Convolution.L1Algebra`, `L1Conv 𝕜 μ` is equipped with the convolution product
and, for commutative `G`, with the involution `f⋆(x) = conj (f (-x))`. A type synonym is needed
since `Lp 𝕜 1 μ` already carries the pointwise `Star`, which is not this involution.

In this file we transfer the normed space structure of `Lp E 1 μ` to `L1Conv E μ`, so that
`L1Conv.ofL1Conv` is a linear isometry equivalence (`L1Conv.linearIsometryEquiv`).
-/

@[expose] public section

namespace MeasureTheory

/-- A type synonym for `Lp E 1 μ`, which carries the convolution product and the involution of
`L¹(G)`. Use `L1Conv.toL1Conv` and `L1Conv.ofL1Conv` to go back and forth. -/
structure L1Conv (E : Type*) [NormedAddCommGroup E] {G : Type*} [MeasurableSpace G]
    (μ : Measure G) where
  /-- Converts an element of `Lp E 1 μ` to `L1Conv E μ`. -/ toL1Conv ::
  /-- Converts an element of `L1Conv E μ` back to `Lp E 1 μ`. -/ ofL1Conv : Lp E 1 μ

namespace L1Conv

section NormedAddCommGroup

variable {E G R : Type*} [NormedAddCommGroup E] [MeasurableSpace G] {μ : Measure G}

lemma ofL1Conv_toL1Conv (f : Lp E 1 μ) : (toL1Conv f : L1Conv E μ).ofL1Conv = f := rfl

@[simp] lemma toL1Conv_ofL1Conv (f : L1Conv E μ) : toL1Conv f.ofL1Conv = f := rfl

lemma ofL1Conv_injective : Function.Injective (ofL1Conv : L1Conv E μ → Lp E 1 μ) :=
  fun _ _ h ↦ congrArg toL1Conv h

lemma ofL1Conv_surjective : Function.Surjective (ofL1Conv : L1Conv E μ → Lp E 1 μ) :=
  fun f ↦ ⟨toL1Conv f, rfl⟩

@[ext]
protected theorem ext {f g : L1Conv E μ} (h : f.ofL1Conv = g.ofL1Conv) : f = g :=
  ofL1Conv_injective h

variable (E μ) in
/-- `L1Conv.ofL1Conv` as an equivalence. -/
protected def equiv : L1Conv E μ ≃ Lp E 1 μ where
  toFun := ofL1Conv
  invFun := toL1Conv
  left_inv _ := rfl
  right_inv _ := rfl

instance : AddCommGroup (L1Conv E μ) := (L1Conv.equiv E μ).addCommGroup

@[simp] lemma ofL1Conv_zero : (0 : L1Conv E μ).ofL1Conv = 0 := rfl

@[simp] lemma toL1Conv_zero : (toL1Conv 0 : L1Conv E μ) = 0 := rfl

@[simp] lemma ofL1Conv_add (f g : L1Conv E μ) : (f + g).ofL1Conv = f.ofL1Conv + g.ofL1Conv := rfl

@[simp] lemma toL1Conv_add (f g : Lp E 1 μ) :
    (toL1Conv (f + g) : L1Conv E μ) = toL1Conv f + toL1Conv g := rfl

@[simp] lemma ofL1Conv_neg (f : L1Conv E μ) : (-f).ofL1Conv = -f.ofL1Conv := rfl

@[simp] lemma toL1Conv_neg (f : Lp E 1 μ) : (toL1Conv (-f) : L1Conv E μ) = -toL1Conv f := rfl

@[simp] lemma ofL1Conv_sub (f g : L1Conv E μ) : (f - g).ofL1Conv = f.ofL1Conv - g.ofL1Conv := rfl

@[simp] lemma toL1Conv_sub (f g : Lp E 1 μ) :
    (toL1Conv (f - g) : L1Conv E μ) = toL1Conv f - toL1Conv g := rfl

variable (E μ) in
/-- `L1Conv.ofL1Conv` as an additive equivalence. -/
protected def addEquiv : L1Conv E μ ≃+ Lp E 1 μ where
  __ := L1Conv.equiv E μ
  map_add' _ _ := rfl

instance [Semiring R] [Module R (Lp E 1 μ)] : Module R (L1Conv E μ) :=
  fast_instance% (L1Conv.addEquiv E μ).module R

@[simp] lemma ofL1Conv_smul [Semiring R] [Module R (Lp E 1 μ)] (c : R) (f : L1Conv E μ) :
    (c • f).ofL1Conv = c • f.ofL1Conv := rfl

@[simp] lemma toL1Conv_smul [Semiring R] [Module R (Lp E 1 μ)] (c : R) (f : Lp E 1 μ) :
    (toL1Conv (c • f) : L1Conv E μ) = c • toL1Conv f := rfl

noncomputable instance : NormedAddCommGroup (L1Conv E μ) :=
  NormedAddCommGroup.induced _ _ (L1Conv.addEquiv E μ) (L1Conv.addEquiv E μ).injective

@[simp] lemma norm_ofL1Conv (f : L1Conv E μ) : ‖f.ofL1Conv‖ = ‖f‖ := rfl

@[simp] lemma norm_toL1Conv (f : Lp E 1 μ) : ‖(toL1Conv f : L1Conv E μ)‖ = ‖f‖ := rfl

@[simp] lemma nnnorm_ofL1Conv (f : L1Conv E μ) : ‖f.ofL1Conv‖₊ = ‖f‖₊ := rfl

@[simp] lemma nnnorm_toL1Conv (f : Lp E 1 μ) : ‖(toL1Conv f : L1Conv E μ)‖₊ = ‖f‖₊ := rfl

lemma isometry_ofL1Conv : Isometry (ofL1Conv : L1Conv E μ → Lp E 1 μ) := fun _ _ ↦ rfl

lemma isometry_toL1Conv : Isometry (toL1Conv : Lp E 1 μ → L1Conv E μ) := fun _ _ ↦ rfl

@[fun_prop]
lemma continuous_ofL1Conv : Continuous (ofL1Conv : L1Conv E μ → Lp E 1 μ) :=
  isometry_ofL1Conv.continuous

@[fun_prop]
lemma continuous_toL1Conv : Continuous (toL1Conv : Lp E 1 μ → L1Conv E μ) :=
  isometry_toL1Conv.continuous

instance [CompleteSpace E] : CompleteSpace (L1Conv E μ) :=
  (isometry_ofL1Conv.isUniformInducing.completeSpace_congr ofL1Conv_surjective).2 inferInstance

instance [NormedField R] [NormedSpace R (Lp E 1 μ)] : NormedSpace R (L1Conv E μ) where
  norm_smul_le c f := norm_smul_le c f.ofL1Conv

end NormedAddCommGroup

section NormedField

variable {𝕜 G : Type*} [NormedField 𝕜] [MeasurableSpace G] {μ : Measure G}

variable (𝕜 μ) in
/-- `L1Conv.ofL1Conv` as a linear isometry equivalence. -/
def linearIsometryEquiv : L1Conv 𝕜 μ ≃ₗᵢ[𝕜] Lp 𝕜 1 μ where
  __ := L1Conv.addEquiv 𝕜 μ
  map_smul' _ _ := rfl
  norm_map' _ := rfl

@[simp]
lemma linearIsometryEquiv_apply (f : L1Conv 𝕜 μ) : linearIsometryEquiv 𝕜 μ f = f.ofL1Conv :=
  rfl

@[simp]
lemma symm_linearIsometryEquiv_apply (f : Lp 𝕜 1 μ) :
    (linearIsometryEquiv 𝕜 μ).symm f = toL1Conv f :=
  rfl

end NormedField

end L1Conv

end MeasureTheory
