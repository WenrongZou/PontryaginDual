/-
Copyright (c) 2026 Wenrong Zou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wenrong Zou
-/
module

public import Mathlib.Analysis.CStarAlgebra.Basic
public import Mathlib.Analysis.Convolution
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.MeasureTheory.Function.LpSpace.DomAct.Continuous
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import PontryaginDuality.Mathlib.Analysis.Normed.WithConv

import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import PontryaginDuality.Mathlib.MeasureTheory.Function.ContinuousMapDense

/-!
# The convolution algebra `L¹(G)`

For a locally compact additive group `G` with Haar measure `μ`, we define the convolution
`MeasureTheory.L1.conv f g = ∫ y, f y • τ_y g ∂μ` of `f, g ∈ Lp 𝕜 1 μ` and, for commutative `G`, the
involution `MeasureTheory.L1.involution f = (x ↦ conj (f (-x)))`. They make
`WithConv (Lp 𝕜 1 μ)` a non-unital normed ring, which is commutative if `G` is, and a normed
`⋆`-ring if `G` is commutative.

## Implementation notes

The product is an `L¹(G)`-valued Bochner integral rather than `MeasureTheory.convolution`, whose
integrability and associativity lemmas need `[SFinite μ]` and `[MeasurableAdd₂ G]`; these fail for
general locally compact groups. `coeFn_conv_of_hasCompactSupport` relates the two.

The algebra structure lives on the type synonym `WithConv (Lp 𝕜 1 μ)`: `Lp 𝕜 1 μ` already carries
the pointwise `Star`, which is not the involution of `L¹(G)`.

## TODO

* The involution for non-commutative `G` (needs the modular function).
* The multiplicative version.
-/

@[expose] public section

open MeasureTheory Measure Filter Topology WithConv
open scoped ENNReal ComplexConjugate Convolution

namespace MeasureTheory.L1

variable {G 𝕜 : Type*} [RCLike 𝕜] [MeasurableSpace G]

section AddGroup

variable [AddGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G] [LocallyCompactSpace G]
  [BorelSpace G] {μ : Measure G} [μ.IsAddHaarMeasure] [μ.Regular]

/-- The convolution `f ⋆ g = ∫ y, f y • τ_y g ∂μ` of `f, g ∈ L¹(G)`, where
`τ_y g = (x ↦ g (-y + x))`. -/
noncomputable def conv (f g : Lp 𝕜 1 μ) : Lp 𝕜 1 μ :=
  ∫ y, f y • (DomAddAct.mk (-y) +ᵥ g) ∂μ

theorem continuous_translate (g : Lp 𝕜 1 μ) : Continuous fun y : G ↦ DomAddAct.mk (-y) +ᵥ g :=
  have : Fact ((1 : ℝ≥0∞) ≠ ∞) := ⟨ENNReal.one_ne_top⟩
  (DomAddAct.continuous_mk.comp continuous_neg).vadd continuous_const

theorem integrable_smul_translate (f g : Lp 𝕜 1 μ) :
    Integrable (fun y ↦ f y • (DomAddAct.mk (-y) +ᵥ g)) μ := by
  refine ⟨?_, ((L1.integrable_coeFn f).norm.mul_const ‖g‖).hasFiniteIntegral.mono
    (.of_forall fun y ↦ by simp [norm_smul])⟩
  -- `f` is an a.e. limit of continuous functions with compact support.
  have (n : ℕ) : ∃ φ : G → 𝕜, HasCompactSupport φ ∧ eLpNorm (⇑f - φ) 1 μ ≤ (n : ℝ≥0∞)⁻¹ ∧
      Continuous φ ∧ MemLp φ 1 μ :=
    (Lp.memLp f).exists_hasCompactSupport_eLpNorm_sub_le' ENNReal.one_ne_top (by simp)
  choose φ hφ hfφ hφ' _ using this
  have : TendstoInMeasure μ φ atTop f :=
    tendstoInMeasure_of_tendsto_eLpNorm one_ne_zero <|
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        ENNReal.tendsto_inv_nat_nhds_zero (fun _ ↦ zero_le)
        fun n ↦ eLpNorm_sub_comm (φ n) f 1 μ ▸ hfφ n
  obtain ⟨ns, -, hns⟩ := this.exists_seq_tendsto_ae
  refine aestronglyMeasurable_of_tendsto_ae atTop (fun n ↦ ?_) (hns.mono fun y hy ↦ hy.smul_const _)
  exact (((hφ' (ns n)).smul (continuous_translate g)).stronglyMeasurable_of_hasCompactSupport
    (hφ (ns n)).smul_right).aestronglyMeasurable

omit [LocallyCompactSpace G] [μ.Regular] in
theorem norm_conv_le (f g : Lp 𝕜 1 μ) : ‖conv f g‖ ≤ ‖f‖ * ‖g‖ := by
  rw [L1.norm_eq_integral_norm f, ← integral_mul_const]
  exact (norm_integral_le_integral_norm _).trans_eq (by simp [norm_smul])

omit [LocallyCompactSpace G] [μ.Regular] in
theorem translate_smul (c : G) (a : 𝕜) (f : Lp 𝕜 1 μ) :
    DomAddAct.mk c +ᵥ a • f = a • (DomAddAct.mk c +ᵥ f) :=
  (Lp.compMeasurePreservingₗ 𝕜 _ _).map_smul a f

omit [LocallyCompactSpace G] [μ.Regular] in
theorem translate_conv (c : G) (f g : Lp 𝕜 1 μ) :
    DomAddAct.mk c +ᵥ conv f g = conv (DomAddAct.mk c +ᵥ f) g := by
  let L : Lp 𝕜 1 μ →ₗᵢ[𝕜] Lp 𝕜 1 μ :=
    Lp.compMeasurePreservingₗᵢ 𝕜 (c + ·) (measurePreserving_add_left μ c)
  calc DomAddAct.mk c +ᵥ conv f g
    _ = ∫ y, DomAddAct.mk c +ᵥ f y • (DomAddAct.mk (-y) +ᵥ g) ∂μ :=
      (L.integral_comp_comm _).symm
    _ = ∫ y, f y • (DomAddAct.mk (-y + c) +ᵥ g) ∂μ := by
      simp only [translate_smul, vadd_vadd, ← DomAddAct.mk_add]
    _ = ∫ y, f (c + y) • (DomAddAct.mk (-(c + y) + c) +ᵥ g) ∂μ :=
      (integral_add_left_eq_self (fun y ↦ f y • (DomAddAct.mk (-y + c) +ᵥ g)) c).symm
    _ = conv (DomAddAct.mk c +ᵥ f) g := by
      refine integral_congr_ae ?_
      filter_upwards [DomAddAct.vadd_Lp_ae_eq (DomAddAct.mk c) f] with y hy
      rw [hy]
      simp

theorem conv_add (f g h : Lp 𝕜 1 μ) : conv f (g + h) = conv f g + conv f h := by
  simp only [conv, DomAddAct.vadd_Lp_add, smul_add]
  exact MeasureTheory.integral_add (integrable_smul_translate f g)
    (integrable_smul_translate f h)

theorem add_conv (f g h : Lp 𝕜 1 μ) : conv (f + g) h = conv f h + conv g h := by
  rw [conv, conv, conv,
    ← MeasureTheory.integral_add (integrable_smul_translate f h) (integrable_smul_translate g h)]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_add f g] with y hy
  rw [hy, Pi.add_apply, add_smul]

omit [LocallyCompactSpace G] [μ.Regular] in
theorem zero_conv (f : Lp 𝕜 1 μ) : conv 0 f = 0 := by
  refine (integral_congr_ae ?_).trans (MeasureTheory.integral_zero _ _)
  filter_upwards [Lp.coeFn_zero 𝕜 1 μ] with y hy
  rw [hy, Pi.zero_apply, zero_smul]

omit [LocallyCompactSpace G] [μ.Regular] in
theorem conv_zero (f : Lp 𝕜 1 μ) : conv f 0 = 0 := by
  simp [conv]

omit [LocallyCompactSpace G] [μ.Regular] in
theorem smul_conv (c : 𝕜) (f g : Lp 𝕜 1 μ) : conv (c • f) g = c • conv f g := by
  rw [conv, conv, ← MeasureTheory.integral_smul]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_smul c f] with y hy
  rw [hy, Pi.smul_apply, smul_assoc]

omit [LocallyCompactSpace G] [μ.Regular] in
theorem conv_smul (c : 𝕜) (f g : Lp 𝕜 1 μ) : conv f (c • g) = c • conv f g := by
  simp only [conv, translate_smul, smul_comm _ c, MeasureTheory.integral_smul]

theorem conv_assoc (f g h : Lp 𝕜 1 μ) : conv (conv f g) h = conv f (conv g h) := by
  -- `conv · h` is continuous linear, so it commutes with the integral.
  let R : Lp 𝕜 1 μ →L[𝕜] Lp 𝕜 1 μ := LinearMap.mkContinuous
    { toFun := (conv · h), map_add' := (add_conv · · h), map_smul' := (smul_conv · · h) } ‖h‖
    fun k ↦ (norm_conv_le k h).trans_eq (mul_comm _ _)
  calc conv (conv f g) h
    _ = ∫ y, conv (f y • (DomAddAct.mk (-y) +ᵥ g)) h ∂μ :=
      (R.integral_comp_comm (integrable_smul_translate f g)).symm
    _ = conv f (conv g h) := by
      simp only [smul_conv, ← translate_conv]
      rfl

/-- The convolution product on `WithConv (Lp 𝕜 1 μ)`. -/
noncomputable instance instMul : Mul (WithConv (Lp 𝕜 1 μ)) where
  mul f g := toConv (conv f.ofConv g.ofConv)

omit [LocallyCompactSpace G] [μ.Regular] in
@[simp]
theorem ofConv_mul (f g : WithConv (Lp 𝕜 1 μ)) : (f * g).ofConv = conv f.ofConv g.ofConv :=
  rfl

omit [LocallyCompactSpace G] [μ.Regular] in
theorem toConv_conv (f g : Lp 𝕜 1 μ) : toConv (conv f g) = toConv f * toConv g :=
  rfl

noncomputable instance instNonUnitalNormedRing : NonUnitalNormedRing (WithConv (Lp 𝕜 1 μ)) where
  __ := (inferInstance : NormedAddCommGroup (WithConv (Lp 𝕜 1 μ)))
  left_distrib f g h := WithConv.ext (conv_add f.ofConv g.ofConv h.ofConv)
  right_distrib f g h := WithConv.ext (add_conv f.ofConv g.ofConv h.ofConv)
  zero_mul f := WithConv.ext (zero_conv f.ofConv)
  mul_zero f := WithConv.ext (conv_zero f.ofConv)
  mul_assoc f g h := WithConv.ext (conv_assoc f.ofConv g.ofConv h.ofConv)
  norm_mul_le f g := norm_conv_le f.ofConv g.ofConv

instance instIsScalarTower : IsScalarTower 𝕜 (WithConv (Lp 𝕜 1 μ)) (WithConv (Lp 𝕜 1 μ)) where
  smul_assoc c f g := WithConv.ext (smul_conv c f.ofConv g.ofConv)

instance instSMulCommClass : SMulCommClass 𝕜 (WithConv (Lp 𝕜 1 μ)) (WithConv (Lp 𝕜 1 μ)) where
  smul_comm c f g := WithConv.ext (conv_smul c f.ofConv g.ofConv).symm

theorem continuous_conv : Continuous fun p : Lp 𝕜 1 μ × Lp 𝕜 1 μ ↦ conv p.1 p.2 :=
  continuous_ofConv.comp ((continuous_toConv.comp continuous_fst).mul
    (continuous_toConv.comp continuous_snd) :
      Continuous fun p : Lp 𝕜 1 μ × Lp 𝕜 1 μ ↦ toConv p.1 * toConv p.2)

/-- **Approximate units**: `u ⋆ f` is close to `f` if `u ≥ 0` has integral `1` and is supported
near `0`. -/
theorem exists_nhds_zero_norm_conv_sub_lt (f : Lp 𝕜 1 μ) {ε : ℝ} (hε : 0 < ε) :
    ∃ U ∈ 𝓝 (0 : G), ∀ u : Lp 𝕜 1 μ, (∀ᵐ x ∂μ, u x = (‖u x‖ : 𝕜)) → ‖u‖ = 1 →
      (∀ᵐ x ∂μ, x ∉ U → u x = 0) → ‖conv u f - f‖ < ε := by
  have hf : Continuous fun y : G ↦ ‖(DomAddAct.mk (-y) +ᵥ f) - f‖ :=
    ((continuous_translate f).sub continuous_const).norm
  refine ⟨{y | ‖(DomAddAct.mk (-y) +ᵥ f) - f‖ < ε / 2},
    (hf.tendsto 0).eventually (gt_mem_nhds (by simpa using half_pos hε)), fun u hu hu1 huU ↦ ?_⟩
  have hu' : ∫ y, u y ∂μ = 1 := by
    rw [integral_congr_ae hu, integral_ofReal, ← L1.norm_eq_integral_norm, hu1, RCLike.ofReal_one]
  have key : conv u f - f = ∫ y, u y • ((DomAddAct.mk (-y) +ᵥ f) - f) ∂μ := by
    simp only [smul_sub]
    rw [MeasureTheory.integral_sub (integrable_smul_translate u f)
      ((L1.integrable_coeFn u).smul_const f), integral_smul_const, hu', one_smul, conv]
  calc ‖conv u f - f‖
    _ ≤ ∫ y, ‖u y • ((DomAddAct.mk (-y) +ᵥ f) - f)‖ ∂μ := key ▸ norm_integral_le_integral_norm _
    _ ≤ ∫ y, ‖u y‖ * (ε / 2) ∂μ := by
      refine integral_mono_of_nonneg (.of_forall fun _ ↦ norm_nonneg _)
        ((L1.integrable_coeFn u).norm.mul_const _) ?_
      filter_upwards [huU] with y hy
      by_cases hyU : ‖(DomAddAct.mk (-y) +ᵥ f) - f‖ < ε / 2
      · rw [norm_smul]
        gcongr
      · simp [hy hyU]
    _ < ε := by
      rw [integral_mul_const, ← L1.norm_eq_integral_norm, hu1, one_mul]
      exact half_lt_self hε

end AddGroup

section AddCommGroup

variable [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G] [LocallyCompactSpace G]
  [BorelSpace G] {μ : Measure G} [μ.IsAddHaarMeasure] [μ.Regular]

/-- On continuous compactly supported functions, `conv` is `MeasureTheory.convolution`. -/
theorem coeFn_conv_of_hasCompactSupport {f g : G → 𝕜} (hf : Continuous f)
    (hf' : HasCompactSupport f) (hg : Continuous g) (hg' : HasCompactSupport g) :
    conv (μ := μ) ((hf.integrable_of_hasCompactSupport hf').toL1 f)
      ((hg.integrable_of_hasCompactSupport hg').toL1 g) =ᵐ[μ] f ⋆[.mul 𝕜 𝕜, μ] g := by
  set F : Lp 𝕜 1 μ := (hf.integrable_of_hasCompactSupport hf').toL1 f
  set K : Lp 𝕜 1 μ := (hg.integrable_of_hasCompactSupport hg').toL1 g
  have hF : F =ᵐ[μ] f := Integrable.coeFn_toL1 _
  have hK : K =ᵐ[μ] g := Integrable.coeFn_toL1 _
  let k (x y : G) : 𝕜 := f y * g (x - y)
  have hk : Continuous (Function.uncurry k) := by fun_prop
  have hk' : HasCompactSupport (Function.uncurry k) := by
    refine .intro ((hg'.isCompact.add hf'.isCompact).prod hf'.isCompact) fun p hp ↦ ?_
    by_contra h
    obtain ⟨h1, h2⟩ := mul_ne_zero_iff.1 h
    exact hp ⟨⟨_, subset_tsupport _ h2, _, subset_tsupport _ h1, sub_add_cancel _ _⟩,
      subset_tsupport _ h1⟩
  have hfg : Integrable (f ⋆[.mul 𝕜 𝕜, μ] g) μ := by
    refine (hg'.continuous_convolution_right _ hf.locallyIntegrable
      hg).integrable_of_hasCompactSupport (.intro (hg'.isCompact.add hf'.isCompact) fun x hx ↦ ?_)
    by_contra h
    exact hx (Set.add_subset_add (subset_tsupport g) (subset_tsupport f)
      (support_convolution_subset_swap _ h))
  -- Compare the integrals over sets of finite measure, using Fubini for `k`.
  refine Integrable.ae_eq_of_forall_setIntegral_eq _ _ (L1.integrable_coeFn _) hfg
    fun s hs hμs ↦ ?_
  have : Fact (μ s < ∞) := ⟨hμs⟩
  let T : Lp 𝕜 1 μ →L[𝕜] 𝕜 := (L1.integralCLM' 𝕜).comp (LpToLpRestrictCLM G 𝕜 𝕜 μ 1 s)
  have hT (h : Lp 𝕜 1 μ) : T h = ∫ x in s, h x ∂μ := by
    rw [ContinuousLinearMap.comp_apply, ← L1.integral_eq', L1.integral_eq_integral,
      integral_congr_ae (LpToLpRestrictCLM_coeFn 𝕜 s h)]
  calc ∫ x in s, conv F K x ∂μ
    _ = ∫ y, T (F y • (DomAddAct.mk (-y) +ᵥ K)) ∂μ := by
      rw [← hT, conv, T.integral_comp_comm (integrable_smul_translate F K)]
    _ = ∫ y, ∫ x in s, k x y ∂μ ∂μ := by
      refine integral_congr_ae ?_
      filter_upwards [hF] with y hy
      rw [map_smul, hT, smul_eq_mul, hy, ← integral_const_mul]
      refine integral_congr_ae (ae_restrict_of_ae ?_)
      filter_upwards [DomAddAct.vadd_Lp_ae_eq (DomAddAct.mk (-y)) K,
        (measurePreserving_add_left μ (-y)).quasiMeasurePreserving.tendsto_ae.eventually hK]
        with x hx hx'
      rw [hx, Equiv.symm_apply_apply, vadd_eq_add, hx', neg_add_eq_sub]
    _ = ∫ x in s, ∫ y, k x y ∂μ ∂μ := (integral_integral_swap_of_hasCompactSupport hk hk').symm

theorem conv_comm (f g : Lp 𝕜 1 μ) : conv f g = conv g f := by
  -- By density, we may assume that `f` and `g` are continuous with compact support.
  refine (Lp.dense_hasCompactSupport_continuous ENNReal.one_ne_top).denseRange_val.induction_on₂
    (isClosed_eq continuous_conv (continuous_conv.comp continuous_swap)) ?_ f g
  rintro ⟨f, φ, hf, hφ', hφ⟩ ⟨g, ψ, hg, hψ', hψ⟩
  obtain rfl : f = (hφ.integrable_of_hasCompactSupport hφ').toL1 φ :=
    Lp.ext (hf.trans (Integrable.coeFn_toL1 _).symm)
  obtain rfl : g = (hψ.integrable_of_hasCompactSupport hψ').toL1 ψ :=
    Lp.ext (hg.trans (Integrable.coeFn_toL1 _).symm)
  refine Lp.ext ((coeFn_conv_of_hasCompactSupport hφ hφ' hψ hψ').trans ?_)
  rw [← convolution_flip, ContinuousLinearMap.flip_mul]
  exact (coeFn_conv_of_hasCompactSupport hψ hψ' hφ hφ').symm

noncomputable instance instNonUnitalNormedCommRing :
    NonUnitalNormedCommRing (WithConv (Lp 𝕜 1 μ)) where
  mul_comm f g := WithConv.ext (conv_comm f.ofConv g.ofConv)

/-- The involution `f ↦ (x ↦ conj (f (-x)))` of `L¹(G)`. -/
noncomputable def involution (f : Lp 𝕜 1 μ) : Lp 𝕜 1 μ :=
  Lp.compMeasurePreserving Neg.neg (measurePreserving_neg μ) (star f)

theorem coeFn_involution (f : Lp 𝕜 1 μ) : involution f =ᵐ[μ] fun x ↦ conj (f (-x)) :=
  (Lp.coeFn_compMeasurePreserving _ _).trans
    ((Lp.coeFn_star f).comp_tendsto (measurePreserving_neg μ).quasiMeasurePreserving.tendsto_ae)

private theorem tendsto_neg_ae : Tendsto (Neg.neg : G → G) (ae μ) (ae μ) :=
  (measurePreserving_neg μ).quasiMeasurePreserving.tendsto_ae

@[simp]
theorem involution_involution (f : Lp 𝕜 1 μ) : involution (involution f) = f := by
  ext1
  filter_upwards [coeFn_involution (involution f),
    tendsto_neg_ae.eventually (coeFn_involution f)] with x h1 h2
  simp only [h1, h2, neg_neg, starRingEnd_self_apply]

@[simp]
theorem norm_involution (f : Lp 𝕜 1 μ) : ‖involution f‖ = ‖f‖ := by
  rw [involution, Lp.norm_compMeasurePreserving, Lp.norm_def, Lp.norm_def,
    eLpNorm_congr_ae (Lp.coeFn_star f), eLpNorm_star]

@[simp]
theorem involution_add (f g : Lp 𝕜 1 μ) : involution (f + g) = involution f + involution g := by
  ext1
  filter_upwards [coeFn_involution (f + g), coeFn_involution f, coeFn_involution g,
    Lp.coeFn_add (involution f) (involution g),
    tendsto_neg_ae.eventually (Lp.coeFn_add f g)] with x h1 h2 h3 h4 h5
  rw [h1, h4, Pi.add_apply, h2, h3, h5, Pi.add_apply, map_add]

@[simp]
theorem involution_smul (c : 𝕜) (f : Lp 𝕜 1 μ) : involution (c • f) = conj c • involution f := by
  ext1
  filter_upwards [coeFn_involution (c • f), coeFn_involution f,
    Lp.coeFn_smul (conj c) (involution f),
    tendsto_neg_ae.eventually (Lp.coeFn_smul c f)] with x h1 h2 h3 h4
  rw [h1, h3, Pi.smul_apply, h2, h4, Pi.smul_apply, smul_eq_mul, smul_eq_mul, map_mul]

theorem involution_translate (c : G) (f : Lp 𝕜 1 μ) :
    involution (DomAddAct.mk c +ᵥ f) = DomAddAct.mk (-c) +ᵥ involution f := by
  ext1
  filter_upwards [coeFn_involution (DomAddAct.mk c +ᵥ f),
    tendsto_neg_ae.eventually (DomAddAct.vadd_Lp_ae_eq (DomAddAct.mk c) f),
    DomAddAct.vadd_Lp_ae_eq (DomAddAct.mk (-c)) (involution f),
    (measurePreserving_add_left μ (-c)).quasiMeasurePreserving.tendsto_ae.eventually
      (coeFn_involution f)] with x h1 h2 h3 h4
  simp only [Equiv.symm_apply_apply, vadd_eq_add] at h2 h3
  rw [h1, h2, h3, h4, neg_add_rev, neg_neg, add_comm]

@[simp]
theorem involution_conv (f g : Lp 𝕜 1 μ) :
    involution (conv f g) = conv (involution f) (involution g) := by
  let L : Lp 𝕜 1 μ →SL[starRingEnd 𝕜] Lp 𝕜 1 μ := LinearMap.mkContinuous
    { toFun := involution, map_add' := involution_add, map_smul' := involution_smul } 1
    fun h ↦ (norm_involution h).le.trans_eq (one_mul _).symm
  calc involution (conv f g)
    _ = ∫ y, involution (f y • (DomAddAct.mk (-y) +ᵥ g)) ∂μ :=
      (L.integral_comp_commSL RCLike.conj_smul (integrable_smul_translate f g)).symm
    _ = ∫ y, conj (f y) • (DomAddAct.mk y +ᵥ involution g) ∂μ := by
      simp only [involution_smul, involution_translate, neg_neg]
    _ = ∫ y, conj (f (-y)) • (DomAddAct.mk (-y) +ᵥ involution g) ∂μ :=
      (integral_neg_eq_self (fun y ↦ conj (f y) • (DomAddAct.mk y +ᵥ involution g)) μ).symm
    _ = conv (involution f) (involution g) := by
      refine integral_congr_ae ?_
      filter_upwards [coeFn_involution f] with y hy
      rw [hy]

/-- The involution of `L¹(G)` as the `star` of `WithConv (Lp 𝕜 1 μ)`. -/
noncomputable instance instStar : Star (WithConv (Lp 𝕜 1 μ)) where
  star f := toConv (involution f.ofConv)

@[simp]
theorem ofConv_star (f : WithConv (Lp 𝕜 1 μ)) : (star f).ofConv = involution f.ofConv :=
  rfl

theorem toConv_involution (f : Lp 𝕜 1 μ) : toConv (involution f) = star (toConv f) :=
  rfl

noncomputable instance instStarRing : StarRing (WithConv (Lp 𝕜 1 μ)) where
  star_involutive f := WithConv.ext (involution_involution f.ofConv)
  star_mul f g := WithConv.ext ((involution_conv f.ofConv g.ofConv).trans (conv_comm _ _))
  star_add f g := WithConv.ext (involution_add f.ofConv g.ofConv)

instance instStarModule : StarModule 𝕜 (WithConv (Lp 𝕜 1 μ)) where
  star_smul c f := WithConv.ext (involution_smul c f.ofConv)

instance instNormedStarGroup : NormedStarGroup (WithConv (Lp 𝕜 1 μ)) where
  norm_star_le f := (norm_involution f.ofConv).le

end AddCommGroup

end MeasureTheory.L1
