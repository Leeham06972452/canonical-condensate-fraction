import BoseEinstein.CanonicalColdDiagonalTrace
import BoseEinstein.CanonicalMarkedColdHeatAffine
import BoseEinstein.CanonicalMarkedColdHeatMass
import Mathlib.Data.Fintype.CardEmbedding

/-! # The physical normal heat moment as a canonical cut bound -/

namespace BoseEinstein

open MeasureTheory Filter Set
open OAI.HardSphere
open scoped ComplexConjugate ENNReal

open private measurable_coldHeatFeature from BoseEinstein.CanonicalMarkedColdHeatTraceClass
open private lintegral_configuration_prod from BoseEinstein.CanonicalMarkedColdHeatProduct
open private exists_freeTorusHeatKernel_fixedSide_bound from BoseEinstein.OpenArmCanonicalSubperiodDiameterLoss

noncomputable section

private theorem ofReal_norm_integral_weighted_sq_le {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {w : X → ℝ} (hw : Measurable w) (hw₀ : ∀ x, 0 ≤ w x) {f : X → ℂ} (hf : Measurable f) :
    ENNReal.ofReal (‖∫ x, (w x : ℂ) * f x ∂μ‖ ^ 2) ≤
      (∫⁻ x, ENNReal.ofReal (w x) ∂μ) *
        ∫⁻ x, ENNReal.ofReal (w x) * ENNReal.ofReal (‖f x‖ ^ 2) ∂μ := by
  let g (x : X) := (Real.sqrt (w x) : ℂ)
  have hg : Measurable g := Complex.continuous_ofReal.measurable.comp (Real.continuous_sqrt.measurable.comp hw)
  have h := enorm_integral_conj_mul_sq_le μ (f := g) (g := fun x ↦ g x * f x) hg (hg.mul hf)
  have hInt (x : X) : conj (g x) * (g x * f x) = (w x : ℂ) * f x := by
    unfold g
    rw [Complex.conj_ofReal, ← mul_assoc, ← Complex.ofReal_mul, Real.mul_self_sqrt (hw₀ x)]
  have hPow (x : X) : ‖g x‖ₑ ^ 2 = ENNReal.ofReal (w x) := by
    rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
    change ENNReal.ofReal (‖(Real.sqrt (w x) : ℂ)‖ ^ 2) = _
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (hw₀ x)]
  have hPow' (x : X) : ‖f x‖ₑ ^ 2 = ENNReal.ofReal (‖f x‖ ^ 2) := by
    rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
  simp_rw [hInt, enorm_mul (g _), mul_pow, hPow, hPow'] at h
  rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)] at h
  exact h

theorem ofReal_coldLocalizedHeatFeature (L : SideLength) {h : ℝ} (hh : 0 < h)
    (ψ : Torus L → ℝ) (x z : Torus L) :
    ENNReal.ofReal (coldLocalizedHeatFeature L h ψ x z) =
      ENNReal.ofReal (Real.sqrt (ψ x)) * freeTorusHeatKernel L h x z := by
  unfold coldLocalizedHeatFeature
  rw [ENNReal.ofReal_mul (Real.sqrt_nonneg _),
    ENNReal.ofReal_toReal (freeTorusHeatKernel_ne_top L hh x z)]

theorem lintegral_coldLocalizedHeatFeature_col_le_one (L : SideLength) {h : ℝ} (hh : 0 < h)
    {ψ : Torus L → ℝ} (hψ : ∀ x, ψ x ≤ 1) (z : Torus L) :
    (∫⁻ x, ENNReal.ofReal (coldLocalizedHeatFeature L h ψ x z)) ≤ 1 := by
  refine (lintegral_mono (g := fun x ↦ freeTorusHeatKernel L h x z) ?_).trans_eq
    (lintegral_freeTorusHeatKernel_left L hh z)
  intro x
  change ENNReal.ofReal (coldLocalizedHeatFeature L h ψ x z) ≤ freeTorusHeatKernel L h x z
  rw [ofReal_coldLocalizedHeatFeature L hh]
  have hx : ENNReal.ofReal (Real.sqrt (ψ x)) ≤ 1 := by
    simpa only [Real.sqrt_one, ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt (hψ x))
  exact mul_le_of_le_one_left' hx

theorem lintegral_coldLocalizedHeatFeature_row (L : SideLength) {h : ℝ} (hh : 0 < h)
    (ψ : Torus L → ℝ) (x : Torus L) :
    (∫⁻ z, ENNReal.ofReal (coldLocalizedHeatFeature L h ψ x z)) = ENNReal.ofReal (Real.sqrt (ψ x)) := by
  simp_rw [ofReal_coldLocalizedHeatFeature L hh]
  rw [lintegral_const_mul _ (measurable_freeTorusHeatKernel_right L h x),
    lintegral_freeTorusHeatKernel_right L hh, mul_one]

/-- The ordered normal position weight, with all original particle labels
distinct. -/
def coldOrderedPositionWeight (b : Box) (k : ℕ) (θ : Torus b.side → ℝ) (X : Configuration b) : ℝ :=
  ∑ e : Fin k ↪ Fin b.particles, ∏ i, θ (X (e i))

private theorem coldOrderedPositionWeight_relabel (b : Box) (k : ℕ) (θ : Torus b.side → ℝ)
    (σ : Equiv.Perm (Fin b.particles)) (X : Configuration b) :
    coldOrderedPositionWeight b k θ (relabelConfiguration b σ X) = coldOrderedPositionWeight b k θ X := by
  unfold coldOrderedPositionWeight
  simp only [relabelConfiguration_apply]
  let E := (Equiv.refl (Fin k)).embeddingCongr σ
  exact Equiv.sum_comp E (fun e : Fin k ↪ Fin b.particles ↦ ∏ i, θ (X (e i)))

private theorem measurable_coldOrderedPositionWeight (b : Box) (k : ℕ) {θ : Torus b.side → ℝ}
    (hθ : Measurable θ) : Measurable (coldOrderedPositionWeight b k θ) :=
  Finset.measurable_fun_sum _ fun e _ ↦ Finset.measurable_fun_prod _ fun i _ ↦ hθ.comp (measurable_pi_apply (e i))

set_option maxHeartbeats 2000000 in
private theorem normalHeat_smearedNorm_le_weightedPosition (b : Box) (m k : ℕ) (a : {a : ℝ // 0 < a})
    {h : ℝ} (hh : 0 < h) {ψ : Torus b.side → ℝ} (hψ : Measurable ψ) (hψB : ∀ x, ψ x ≤ 1)
    (g : Torus b.side → ColdTorusL2 b.side)
    (hg : ∀ z, g z =ᵐ[volume] fun x ↦ (coldLocalizedHeatFeature b.side h ψ x z : ℂ))
    (z : Configuration (b.withParticles k)) (j : HardSphereEigenIndex (b.withParticles (m + k)) a) :
    let B := b.withParticles (m + k)
    let D := hardSphereSmearedAnnihilationProduct b a.val m k (fun i ↦ g (z i))
    let f := (hardSphereEigenbasis B a j).val.val
    ENNReal.ofReal (‖D (hardSphereEigenbasis B a j)‖ ^ 2) ≤
      ((m + k).descFactorial k : ℝ≥0∞) *
        ∫⁻ X : Configuration B, (∏ i : Fin k,
          ENNReal.ofReal (coldLocalizedHeatFeature b.side h ψ (X (Fin.natAdd m i)) (z i))) *
            ENNReal.ofReal (‖f X‖ ^ 2) := by
  intro B D f
  let A := b.withParticles m
  let P := b.withParticles k
  let μ := (volume : Measure (Configuration A))
  let ν := (volume : Measure (Configuration P))
  let e := hardSphereEigenbasis B a j
  let out := (D e).val.val
  let F (i : Fin k) (x : Torus b.side) := coldLocalizedHeatFeature b.side h ψ x (z i)
  let H (x : Configuration P) := ∏ i, F i (x i)
  have hF (i : Fin k) : Measurable (F i) :=
    (measurable_coldHeatFeature b.side h hψ).comp (measurable_id.prodMk measurable_const)
  have hF₀ (i : Fin k) (x : Torus b.side) : 0 ≤ F i x :=
    mul_nonneg (Real.sqrt_nonneg _) ENNReal.toReal_nonneg
  have hH : Measurable H := Finset.measurable_fun_prod _ fun i _ ↦ (hF i).comp (measurable_pi_apply i)
  have hH₀ (x : Configuration P) : 0 ≤ H x := Finset.prod_nonneg (fun i _ ↦ hF₀ i (x i))
  have hEH (x : Configuration P) : ENNReal.ofReal (H x) = ∏ i, ENNReal.ofReal (F i (x i)) :=
    ENNReal.ofReal_prod_of_nonneg (fun i _ ↦ hF₀ i (x i))
  have hH₁ : (∫⁻ x : Configuration P, ENNReal.ofReal (H x) ∂ν) ≤ 1 := by
    simp_rw [hEH]
    rw [lintegral_configuration_prod b k (fun i x ↦ ENNReal.ofReal (F i x)) (fun i ↦ (hF i).ennreal_ofReal)]
    exact Finset.prod_le_one (fun i _ ↦ lintegral_coldLocalizedHeatFeature_col_le_one b.side hh hψB (z i))
  obtain ⟨C, hC, hHeat⟩ := exists_freeTorusHeatKernel_fixedSide_bound b.side hh
  have hFBound (i : Fin k) (x : Torus b.side) : ‖(F i x : ℂ)‖ ≤ C.toReal := by
    rw [Complex.norm_real, Real.norm_of_nonneg (hF₀ _ _)]
    change Real.sqrt (ψ x) * (freeTorusHeatKernel b.side h x (z i)).toReal ≤ _
    have hR : Real.sqrt (ψ x) ≤ 1 := by simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt (hψB x)
    exact (mul_le_of_le_one_left ENNReal.toReal_nonneg hR).trans (ENNReal.toReal_mono hC (hHeat x (z i)))
  obtain ⟨N, f₀, hf₀, hfB, hfEq⟩ := exists_bounded_hardSphereEigenvector_representative B a j
  have hfEq' : f =ᵐ[volume] f₀ := hfEq
  have hJoin := joinConfiguration_preserving m k b.side
  let J := joinConfiguration m k b.side
  let Q (Y : Configuration A) (x : Configuration P) := f₀ (J (Y, x))
  have hQ (Y : Configuration A) : Measurable (Q Y) :=
    hf₀.comp (hJoin.measurable.comp (measurable_const.prodMk measurable_id))
  have hN : 0 ≤ N := (norm_nonneg (f₀ 0)).trans (hfB 0)
  have hOut := hardSphereSmearedAnnihilationProduct_ae_of_bounded b a.val m k
    (fun i ↦ g (z i)) (fun i x ↦ (F i x : ℂ)) C.toReal ENNReal.toReal_nonneg
    (fun i ↦ Complex.continuous_ofReal.measurable.comp (hF i)) hFBound (fun i ↦ hg (z i))
    e f₀ N hN hf₀ hfB hfEq'
  let n := (m + k).descFactorial k
  have hPt : ∀ᵐ Y ∂μ, ENNReal.ofReal (‖out Y‖ ^ 2) ≤
      (n : ℝ≥0∞) * ∫⁻ x : Configuration P, ENNReal.ofReal (H x) * ENNReal.ofReal (‖Q Y x‖ ^ 2) ∂ν := by
    filter_upwards [hOut] with Y hY
    have hEq (x : Configuration P) : (∏ i, conj (F i (x i) : ℂ)) * f₀ (J (Y, x)) =
        (H x : ℂ) * Q Y x := by
      simp only [Complex.conj_ofReal, H, Complex.ofReal_prod, Q]
    change out Y = ((Real.sqrt (n : ℝ)) : ℂ) *
      ∫ x : Configuration P, (∏ i, conj (F i (x i) : ℂ)) * f₀ (J (Y, x)) ∂ν at hY
    simp_rw [hEq] at hY
    rw [hY, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
      Real.sq_sqrt (Nat.cast_nonneg _), ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
    exact mul_le_mul' le_rfl ((ofReal_norm_integral_weighted_sq_le ν hH hH₀ (hQ Y)).trans
      (mul_le_of_le_one_left' hH₁))
  rw [show ‖D e‖ = ‖out‖ from rfl, ← lintegral_ofReal_sq_norm_Lp out]
  refine (lintegral_mono_ae hPt).trans_eq ?_
  let U (p : Configuration A × Configuration P) :=
    ENNReal.ofReal (H p.2) * ENNReal.ofReal (‖f₀ (J p)‖ ^ 2)
  have hU : Measurable U := (hH.ennreal_ofReal.comp measurable_snd).mul
    ((((hf₀.comp hJoin.measurable).norm).pow_const 2).ennreal_ofReal)
  have hRow : Measurable (fun Y : Configuration A ↦ ∫⁻ x : Configuration P, U (Y, x) ∂ν) :=
    hU.lintegral_prod_right'
  change (∫⁻ Y : Configuration A, (n : ℝ≥0∞) * (∫⁻ x : Configuration P, U (Y, x) ∂ν) ∂μ) = _
  rw [lintegral_const_mul _ hRow, ← lintegral_prod U hU.aemeasurable]
  have hW : Measurable (fun X : Configuration B ↦ (∏ i : Fin k, ENNReal.ofReal (F i (X (Fin.natAdd m i)))) *
      ENNReal.ofReal (‖f₀ X‖ ^ 2)) :=
    (Finset.measurable_fun_prod _ fun i _ ↦ (hF i).ennreal_ofReal.comp (measurable_pi_apply (Fin.natAdd m i))).mul
      ((hf₀.norm.pow_const 2).ennreal_ofReal)
  apply congrArg ((n : ℝ≥0∞) * ·)
  calc
    _ = ∫⁻ p, (∏ i, ENNReal.ofReal (F i (J p (Fin.natAdd m i)))) * ENNReal.ofReal (‖f₀ (J p)‖ ^ 2) ∂μ.prod ν := by
      apply lintegral_congr
      intro p
      change ENNReal.ofReal (H p.2) * ENNReal.ofReal (‖f₀ (J p)‖ ^ 2) = _
      rw [hEH]
      simp only [J, joinConfiguration, Fin.addCases_right]
    _ = ∫⁻ X : Configuration B, (∏ i, ENNReal.ofReal (F i (X (Fin.natAdd m i)))) * ENNReal.ofReal (‖f₀ X‖ ^ 2) :=
      hJoin.lintegral_comp hW
    _ = _ := by
      apply lintegral_congr_ae
      filter_upwards [hfEq'] with X hX
      rw [hX]

private theorem lintegral_coldOrderedPositionWeight (b : Box) {k : ℕ}
    {θ : Torus b.side → ℝ} (hθ : Measurable θ) (hθ₀ : ∀ x, 0 ≤ θ x)
    (f : ConfigurationL2 b) (hf : IsBosonic b f) (I : Fin k ↪ Fin b.particles) :
    (∫⁻ X : Configuration b, ENNReal.ofReal (coldOrderedPositionWeight b k θ X) *
        ENNReal.ofReal (‖f X‖ ^ 2)) =
      (b.particles.descFactorial k : ℝ≥0∞) *
        ∫⁻ X : Configuration b, (∏ i, ENNReal.ofReal (θ (X (I i)))) * ENNReal.ofReal (‖f X‖ ^ 2) := by
  classical
  let U (e : Fin k ↪ Fin b.particles) (X : Configuration b) :=
    (∏ i, ENNReal.ofReal (θ (X (e i)))) * ENNReal.ofReal (‖f X‖ ^ 2)
  have hU (e : Fin k ↪ Fin b.particles) : Measurable (U e) :=
    (Finset.measurable_fun_prod _ fun i _ ↦ hθ.ennreal_ofReal.comp (measurable_pi_apply (e i))).mul
      ((Lp.stronglyMeasurable f).measurable.norm.pow_const 2).ennreal_ofReal
  have hEq (e : Fin k ↪ Fin b.particles) : (∫⁻ X, U e X) = ∫⁻ X, U I X := by
    obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair I e I.injective e.injective
    rw [← (measurePreserving_relabelConfiguration b σ).lintegral_comp (hU I)]
    apply lintegral_congr_ae
    filter_upwards [hf σ] with X hX
    have hX' : f (relabelConfiguration b σ X) = f X := by
      rw [show relabelConfiguration b σ X = (fun i ↦ X (σ i)) from
        funext (relabelConfiguration_apply b σ X)]
      exact hX
    simp only [U, relabelConfiguration_apply, hσ, hX']
  calc
    _ = ∫⁻ X, ∑ e, U e X := by
      apply lintegral_congr
      intro X
      rw [coldOrderedPositionWeight, ENNReal.ofReal_sum_of_nonneg
        (fun e _ ↦ Finset.prod_nonneg (fun i _ ↦ hθ₀ (X (e i)))), Finset.sum_mul]
      exact Finset.sum_congr rfl fun e _ ↦ congrArg
        (· * ENNReal.ofReal (‖f X‖ ^ 2)) (ENNReal.ofReal_prod_of_nonneg (fun i _ ↦ hθ₀ (X (e i))))
    _ = ∑ e : Fin k ↪ Fin b.particles, ∫⁻ X, U e X :=
      lintegral_finsetSum _ fun e _ ↦ hU e
    _ = _ := by
      simp only [hEq, Finset.sum_const, Finset.card_univ, Fintype.card_embedding_eq,
        Fintype.card_fin, nsmul_eq_mul, U]

set_option maxHeartbeats 3000000 in
private theorem exists_normalHeat_smearedNorm_measurable_bound
    (b : Box) (m k : ℕ) (a : {a : ℝ // 0 < a})
    {h : ℝ} (hh : 0 < h) {ψ : Torus b.side → ℝ} (hψ : Measurable ψ) (hψB : ∀ x, ψ x ≤ 1)
    (g : Torus b.side → ColdTorusL2 b.side)
    (hg : ∀ z, g z =ᵐ[volume] fun x ↦ (coldLocalizedHeatFeature b.side h ψ x z : ℂ))
    (j : HardSphereEigenIndex (b.withParticles (m + k)) a) :
    let B := b.withParticles (m + k)
    ∃ U : Configuration (b.withParticles k) → ℝ≥0∞, Measurable U ∧
      (∀ z, ENNReal.ofReal (‖hardSphereSmearedAnnihilationProduct b a.val m k
        (fun i ↦ g (z i)) (hardSphereEigenbasis B a j)‖ ^ 2) ≤ U z) ∧
      (∫⁻ z, U z) = ∫⁻ X : Configuration B,
        ENNReal.ofReal (coldOrderedPositionWeight B k (fun x ↦ Real.sqrt (ψ x)) X) *
          ENNReal.ofReal (‖(hardSphereEigenbasis B a j).val.val X‖ ^ 2) := by
  intro B
  let P := Configuration (b.withParticles k)
  let X := Configuration B
  let ν := (volume : Measure P)
  let μ := (volume : Measure X)
  let I : Fin k ↪ Fin B.particles := ⟨Fin.natAdd m, Fin.natAdd_injective k m⟩
  let n := ((m + k).descFactorial k : ℝ≥0∞)
  let F (x z : Torus b.side) := ENNReal.ofReal (coldLocalizedHeatFeature b.side h ψ x z)
  let f := (hardSphereEigenbasis B a j).val.val
  let W (p : P × X) := (∏ i, F (p.2 (I i)) (p.1 i)) * ENNReal.ofReal (‖f p.2‖ ^ 2)
  have hF : Measurable (Function.uncurry F) :=
    (measurable_coldHeatFeature b.side h hψ).ennreal_ofReal
  have hCoords (i : Fin k) : Measurable (fun p : P × X ↦ (p.2 (I i), p.1 i)) :=
    ((measurable_pi_apply (I i)).comp measurable_snd).prodMk ((measurable_pi_apply i).comp measurable_fst)
  have hProd : Measurable (fun p : P × X ↦ ∏ i, F (p.2 (I i)) (p.1 i)) :=
    Finset.measurable_fun_prod _ fun i _ ↦ hF.comp (hCoords i)
  have hW : Measurable W :=
    hProd.mul (((Lp.stronglyMeasurable f).measurable.norm.pow_const 2).ennreal_ofReal.comp measurable_snd)
  have hRows : Measurable (fun z : P ↦ ∫⁻ x : X, W (z, x) ∂μ) := hW.lintegral_prod_right'
  have hfB : IsBosonic B f := (mem_bosonicSubmodule B f).mp (hardSphereEigenbasis B a j).val.property
  have hRow (x : X) :
      (∫⁻ z : P, W (z, x) ∂ν) =
        (∏ i, ENNReal.ofReal (Real.sqrt (ψ (x (I i))))) * ENNReal.ofReal (‖f x‖ ^ 2) := by
    have hFi (i : Fin k) : Measurable (F (x (I i))) :=
      hF.comp (measurable_const.prodMk measurable_id)
    have hPi : Measurable (fun z : P ↦ ∏ i, F (x (I i)) (z i)) :=
      Finset.measurable_fun_prod _ fun i _ ↦ (hFi i).comp (measurable_pi_apply i)
    change (∫⁻ z : P, (∏ i, F (x (I i)) (z i)) * ENNReal.ofReal (‖f x‖ ^ 2) ∂ν) = _
    rw [lintegral_mul_const _ hPi,
      lintegral_configuration_prod b k (fun i ↦ F (x (I i))) hFi]
    simp_rw [show ∀ x, (∫⁻ z, F x z) = ENNReal.ofReal (Real.sqrt (ψ x)) from
      lintegral_coldLocalizedHeatFeature_row b.side hh ψ]
  refine ⟨fun z ↦ n * (∫⁻ x : X, W (z, x) ∂μ), hRows.const_mul n,
    fun z ↦ normalHeat_smearedNorm_le_weightedPosition b m k a hh hψ hψB g hg z j, ?_⟩
  calc
    _ = n * ∫⁻ x : X, ∫⁻ z : P, W (z, x) ∂ν ∂μ := by
      rw [lintegral_const_mul _ hRows, lintegral_lintegral_swap hW.aemeasurable]
    _ = _ := by
      simp_rw [hRow]
      exact (lintegral_coldOrderedPositionWeight B (Real.continuous_sqrt.measurable.comp hψ)
        (fun _ ↦ Real.sqrt_nonneg _) f hfB I).symm

/-- Every normal spectral summand, integrated over its physical localized
heat columns, is bounded by its ordered position factorial moment. -/
theorem lintegral_normalHeat_smearedNorm_le_weightedPosition
    (b : Box) (m k : ℕ) (a : {a : ℝ // 0 < a})
    {h : ℝ} (hh : 0 < h) {ψ : Torus b.side → ℝ} (hψ : Measurable ψ) (hψB : ∀ x, ψ x ≤ 1)
    (g : Torus b.side → ColdTorusL2 b.side)
    (hg : ∀ z, g z =ᵐ[volume] fun x ↦ (coldLocalizedHeatFeature b.side h ψ x z : ℂ))
    (j : HardSphereEigenIndex (b.withParticles (m + k)) a) :
    let B := b.withParticles (m + k)
    (∫⁻ z : Configuration (b.withParticles k),
      ENNReal.ofReal (‖hardSphereSmearedAnnihilationProduct b a.val m k
        (fun i ↦ g (z i)) (hardSphereEigenbasis B a j)‖ ^ 2)) ≤
      ∫⁻ X : Configuration B, ENNReal.ofReal (coldOrderedPositionWeight B k (fun x ↦ Real.sqrt (ψ x)) X) *
        ENNReal.ofReal (‖(hardSphereEigenbasis B a j).val.val X‖ ^ 2) := by
  obtain ⟨U, _, hU, hEq⟩ := exists_normalHeat_smearedNorm_measurable_bound b m k a hh hψ hψB g hg j
  exact (lintegral_mono hU).trans_eq hEq

/-- The normal endpoint in the affine arc moment, with its Gibbs
partition denominator. -/
def coldSmearedProductNormalMoment (b : Box) (m k : ℕ) (a : {a : ℝ // 0 < a})
    (T : Temperature) (g : Fin k → ColdTorusL2 b.side) : ℝ :=
  let B := b.withParticles (m + k)
  let D := hardSphereSmearedAnnihilationProduct b a.val m k g
  (∑' j, boltzmannWeight (hardSphereEigenenergy B a) T j * ‖D (hardSphereEigenbasis B a j)‖ ^ 2) /
    partitionFunction (hardSphereEigenenergy B a) T

private theorem ofReal_coldSmearedProductNormalMoment (b : Box) (m k : ℕ)
    (a : {a : ℝ // 0 < a}) (T : Temperature) (g : Fin k → ColdTorusL2 b.side)
    (hZ : 0 < interactionPartitionFunction (b.withParticles (m + k)) (.hardSphere a) T)
    (hSum : let B := b.withParticles (m + k)
      Summable (fun j ↦ boltzmannWeight (hardSphereEigenenergy B a) T j *
        ‖hardSphereSmearedAnnihilationProduct b a.val m k g (hardSphereEigenbasis B a j)‖ ^ 2)) :
    let B := b.withParticles (m + k)
    ENNReal.ofReal (coldSmearedProductNormalMoment b m k a T g) =
      (ENNReal.ofReal (interactionPartitionFunction B (.hardSphere a) T))⁻¹ *
        ∑' j, ENNReal.ofReal (boltzmannWeight (hardSphereEigenenergy B a) T j) *
          ENNReal.ofReal (‖hardSphereSmearedAnnihilationProduct b a.val m k g
            (hardSphereEigenbasis B a j)‖ ^ 2) := by
  intro B
  let D := hardSphereSmearedAnnihilationProduct b a.val m k g
  let W := boltzmannWeight (hardSphereEigenenergy B a) T
  let e := hardSphereEigenbasis B a
  let Z := interactionPartitionFunction B (.hardSphere a) T
  have hW (j) : 0 ≤ W j := (boltzmannWeight_pos (hardSphereEigenenergy B a) T j).le
  let E := HardSphereEigenIndex B a
  let N (j : E) := ‖D (e j)‖ ^ 2
  have hS : Summable (fun j : E ↦ W j * N j) := hSum
  have hZR : 0 < Z := hZ
  have hCast : ENNReal.ofReal (∑' j : E, W j * N j) =
      ∑' j : E, ENNReal.ofReal (W j) * ENNReal.ofReal (N j) := by
    rw [ENNReal.ofReal_tsum_of_nonneg (fun j ↦ mul_nonneg (hW j) (sq_nonneg _)) hS]
    exact tsum_congr fun j ↦ ENNReal.ofReal_mul (hW j)
  calc
    _ = ENNReal.ofReal ((∑' j : E, W j * N j) / Z) := rfl
    _ = (ENNReal.ofReal (∑' j : E, W j * N j)) / ENNReal.ofReal Z :=
      ENNReal.ofReal_div_of_pos hZR
    _ = (ENNReal.ofReal Z)⁻¹ * ∑' j : E, ENNReal.ofReal (W j) * ENNReal.ofReal (N j) := by
      rw [hCast, div_eq_mul_inv, mul_comm]

set_option maxHeartbeats 3000000 in
/-- The full normalized physical normal Gibbs endpoint of every degree is
bounded by the ordered canonical position factorial moment of the heat
row profile. -/
theorem lintegral_coldSmearedProductNormalMoment_le_canonicalCut
    (b : Box) (m k : ℕ) (a : {a : ℝ // 0 < a}) (T : Temperature)
    (hZ : 0 < interactionPartitionFunction (b.withParticles (m + k)) (.hardSphere a) T)
    {h : ℝ} (hh : 0 < h) {ψ : Torus b.side → ℝ} (hψ : Measurable ψ) (hψB : ∀ x, ψ x ≤ 1)
    (g : Torus b.side → ColdTorusL2 b.side)
    (hg : ∀ z, g z =ᵐ[volume] fun x ↦ (coldLocalizedHeatFeature b.side h ψ x z : ℂ)) :
    let B := b.withParticles (m + k)
    (∫⁻ z : Configuration (b.withParticles k),
      ENNReal.ofReal (coldSmearedProductNormalMoment b m k a T (fun i ↦ g (z i)))) ≤
      ∫⁻ X, ENNReal.ofReal (coldOrderedPositionWeight B k (fun x ↦ Real.sqrt (ψ x)) X)
        ∂canonicalCutLaw B (.hardSphere a) T := by
  intro B
  let P := Configuration (b.withParticles k)
  let ν := (volume : Measure P)
  let E := HardSphereEigenIndex B a
  let W (j : E) := ENNReal.ofReal (boltzmannWeight (hardSphereEigenenergy B a) T j)
  let G := coldOrderedPositionWeight B k (fun x ↦ Real.sqrt (ψ x))
  let Z := ENNReal.ofReal (interactionPartitionFunction B (.hardSphere a) T)
  let : Countable E := countable_hardSphereEigenIndex B a
  choose U hUm hUb hUeq using fun j : E ↦
    exists_normalHeat_smearedNorm_measurable_bound b m k a hh hψ hψB g hg j
  have hU (j : E) : Measurable (fun z : P ↦ W j * U j z) := (hUm j).const_mul (W j)
  have hSum : Measurable (fun z : P ↦ ∑' j : E, W j * U j z) := Measurable.tsum hU
  have hG : Measurable G :=
    measurable_coldOrderedPositionWeight B k (Real.continuous_sqrt.measurable.comp hψ)
  have hG₀ (x) : 0 ≤ G x := Finset.sum_nonneg fun e _ ↦ Finset.prod_nonneg fun i _ ↦ Real.sqrt_nonneg _
  have hGB (x) : G x ≤ (Fintype.card (Fin k ↪ Fin B.particles) : ℝ) := by
    change (∑ e : Fin k ↪ Fin B.particles, ∏ i, Real.sqrt (ψ (x (e i)))) ≤ _
    calc
      _ ≤ ∑ _ : Fin k ↪ Fin B.particles, (1 : ℝ) := Finset.sum_le_sum fun e _ ↦
        Finset.prod_le_one₀ (fun i _ ↦ Real.sqrt_nonneg _) (fun i _ ↦ by
          simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt (hψB (x (e i))))
      _ = _ := by simp
  have hDiag := canonicalCutLaw_lintegral_ofReal_eq_hardSphere_weightedPositionTrace B a T hZ hG hG₀ hGB
    (coldOrderedPositionWeight_relabel B k _)
  have hZ₀ : Z ≠ 0 := (ENNReal.ofReal_pos.mpr hZ).ne'
  have hZt : Z ≠ ∞ := ENNReal.ofReal_ne_top
  obtain ⟨C, hC, hHeat⟩ := exists_freeTorusHeatKernel_fixedSide_bound b.side hh
  let Q := ((m + k).descFactorial k : ℝ≥0∞) * C ^ k
  have hQt : Q ≠ ∞ := ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (ENNReal.pow_ne_top hC)
  have hWave (z : P) (j : E) : ‖hardSphereSmearedAnnihilationProduct b a.val m k
      (fun i ↦ g (z i)) (hardSphereEigenbasis B a j)‖ ^ 2 ≤ Q.toReal := by
    let e := hardSphereEigenbasis B a j
    let f := e.val.val
    have he : ‖f‖ = 1 := (hardSphereEigenbasis B a).orthonormal.norm_eq_one j
    have hB (x z : Torus b.side) : ENNReal.ofReal (coldLocalizedHeatFeature b.side h ψ x z) ≤ C := by
      rw [ofReal_coldLocalizedHeatFeature b.side hh]
      refine (mul_le_of_le_one_left' ?_).trans (hHeat x z)
      simpa only [Real.sqrt_one, ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt (hψB x))
    refine (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp ?_
    rw [ENNReal.ofReal_toReal hQt]
    refine (normalHeat_smearedNorm_le_weightedPosition b m k a hh hψ hψB g hg z j).trans ?_
    have hF : Measurable (fun X : Configuration B ↦ ENNReal.ofReal (‖f X‖ ^ 2)) :=
      (Lp.stronglyMeasurable f).measurable.norm.pow_const 2 |>.ennreal_ofReal
    have hInt : (∫⁻ X : Configuration B, C ^ k * ENNReal.ofReal (‖f X‖ ^ 2)) = C ^ k := by
      rw [lintegral_const_mul _ hF, lintegral_ofReal_sq_norm_Lp, he, one_pow, ENNReal.ofReal_one, mul_one]
    unfold Q
    apply mul_le_mul' le_rfl
    rw [← hInt]
    apply lintegral_mono
    intro X
    apply mul_le_mul' _ le_rfl
    rw [← show (∏ _ : Fin k, C) = C ^ k by simp]
    exact Finset.prod_le_prod fun i _ ↦ hB (X (Fin.natAdd m i)) (z i)
  have hSummable (z : P) : Summable (fun j : E ↦ boltzmannWeight (hardSphereEigenenergy B a) T j *
      ‖hardSphereSmearedAnnihilationProduct b a.val m k (fun i ↦ g (z i)) (hardSphereEigenbasis B a j)‖ ^ 2) := by
    refine ((hardSphereBoltzmannTrace B a T).1.mul_right Q.toReal).of_nonneg_of_le
      (fun j ↦ mul_nonneg (boltzmannWeight_pos (hardSphereEigenenergy B a) T j).le (sq_nonneg _)) (fun j ↦ ?_)
    exact mul_le_mul_of_nonneg_left (hWave z j) (boltzmannWeight_pos (hardSphereEigenenergy B a) T j).le
  calc
    _ ≤ ∫⁻ z : P, Z⁻¹ * (∑' j : E, W j * U j z) ∂ν := by
      apply lintegral_mono
      intro z
      change ENNReal.ofReal (coldSmearedProductNormalMoment b m k a T (fun i ↦ g (z i))) ≤
        Z⁻¹ * (∑' j : E, W j * U j z)
      rw [ofReal_coldSmearedProductNormalMoment b m k a T _ hZ (hSummable z)]
      exact mul_le_mul' le_rfl (ENNReal.tsum_le_tsum fun j ↦ mul_le_mul' le_rfl (hUb j z))
    _ = Z⁻¹ * ∑' j : E, W j * (∫⁻ z : P, U j z ∂ν) := by
      rw [lintegral_const_mul _ hSum, lintegral_tsum (fun j ↦ (hU j).aemeasurable)]
      apply congrArg (Z⁻¹ * ·)
      exact tsum_congr fun j ↦ lintegral_const_mul (W j) (hUm j)
    _ = _ := by
      have hEq : (∑' j : E, W j * (∫⁻ z : P, U j z ∂ν)) =
          Z * (∫⁻ X, ENNReal.ofReal (G X) ∂canonicalCutLaw B (.hardSphere a) T) :=
        (tsum_congr fun j ↦ congrArg (W j * ·) (hUeq j)).trans hDiag.symm
      rw [hEq, ← mul_assoc, ENNReal.inv_mul_cancel hZ₀ hZt, one_mul]

end
end BoseEinstein
