/-
Copyright (c) 2026 Wenrong Zou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wenrong Zou
-/
module

public import Mathlib.Algebra.WithConv
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.Normed.Operator.LinearIsometry

/-!
# Topology and norm on `WithConv`

We transfer the topology, uniform structure, metric and norm of `A` to `WithConv A`, so that
`WithConv.ofConv` is a linear isometry equivalence (`WithConv.linearIsometryEquiv`).
-/

@[expose] public section

namespace WithConv

variable {𝕜 A : Type*}

instance [TopologicalSpace A] : TopologicalSpace (WithConv A) := .induced ofConv ‹_›

instance [UniformSpace A] : UniformSpace (WithConv A) := .comap ofConv ‹_›

instance [PseudoMetricSpace A] : PseudoMetricSpace (WithConv A) := .induced ofConv ‹_›

instance [MetricSpace A] : MetricSpace (WithConv A) := .induced ofConv ofConv_injective ‹_›

instance [SeminormedAddCommGroup A] : SeminormedAddCommGroup (WithConv A) where
  norm x := ‖x.ofConv‖
  dist_eq x y := dist_eq_norm_neg_add x.ofConv y.ofConv

instance [NormedAddCommGroup A] : NormedAddCommGroup (WithConv A) where
  dist_eq x y := dist_eq_norm_neg_add x.ofConv y.ofConv

instance [NormedField 𝕜] [SeminormedAddCommGroup A] [NormedSpace 𝕜 A] :
    NormedSpace 𝕜 (WithConv A) where
  norm_smul_le c x := norm_smul_le c x.ofConv

@[simp] lemma norm_ofConv [SeminormedAddCommGroup A] (x : WithConv A) : ‖x.ofConv‖ = ‖x‖ := rfl

@[simp] lemma norm_toConv [SeminormedAddCommGroup A] (x : A) : ‖toConv x‖ = ‖x‖ := rfl

@[simp] lemma nnnorm_ofConv [SeminormedAddCommGroup A] (x : WithConv A) : ‖x.ofConv‖₊ = ‖x‖₊ := rfl

@[simp] lemma nnnorm_toConv [SeminormedAddCommGroup A] (x : A) : ‖toConv x‖₊ = ‖x‖₊ := rfl

@[fun_prop]
lemma continuous_ofConv [TopologicalSpace A] : Continuous (ofConv : WithConv A → A) :=
  continuous_induced_dom

@[fun_prop]
lemma continuous_toConv [TopologicalSpace A] : Continuous (toConv : A → WithConv A) :=
  continuous_induced_rng.2 continuous_id

lemma isUniformInducing_ofConv [UniformSpace A] : IsUniformInducing (ofConv : WithConv A → A) :=
  ⟨rfl⟩

instance [UniformSpace A] [CompleteSpace A] : CompleteSpace (WithConv A) :=
  (isUniformInducing_ofConv.completeSpace_congr ofConv_surjective).2 ‹_›

variable (𝕜 A) in
/-- `WithConv.ofConv` as a linear isometry equivalence. -/
def linearIsometryEquiv [NormedField 𝕜] [SeminormedAddCommGroup A] [NormedSpace 𝕜 A] :
    WithConv A ≃ₗᵢ[𝕜] A where
  __ := WithConv.linearEquiv 𝕜 A
  norm_map' _ := rfl

@[simp]
lemma linearIsometryEquiv_apply [NormedField 𝕜] [SeminormedAddCommGroup A] [NormedSpace 𝕜 A]
    (x : WithConv A) : linearIsometryEquiv 𝕜 A x = x.ofConv :=
  rfl

@[simp]
lemma symm_linearIsometryEquiv_apply [NormedField 𝕜] [SeminormedAddCommGroup A]
    [NormedSpace 𝕜 A] (x : A) : (linearIsometryEquiv 𝕜 A).symm x = toConv x :=
  rfl

end WithConv
