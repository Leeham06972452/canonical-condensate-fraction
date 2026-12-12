import BoseEinstein.CanonicalColdSingletonNormalOrder
import BoseEinstein.CanonicalColdNormalHeat

/-! # The degree-one anti-normal Gibbs heat bound -/

namespace BoseEinstein

open MeasureTheory Filter Set OAI.HardSphere
open scoped ENNReal InnerProductSpace

open private measurable_coldHeatFeature from BoseEinstein.CanonicalMarkedColdHeatTraceClass
open private exists_freeTorusHeatKernel_fixedSide_bound from BoseEinstein.OpenArmCanonicalSubperiodDiameterLoss

noncomputable section

set_option maxHeartbeats 2600000 in
set_option synthInstance.maxHeartbeats 200000 in
private theorem exists_singletonAntiHeat_smearedNorm_measurable_bound
    (b : Box) (m : ℕ) (a : {a : ℝ // 0 < a})
    {h : ℝ} (hh : 0 < h) {ψ : Torus b.side → ℝ} (hψ : Measurable ψ)
    (hψ₀ : ∀ x, 0 ≤ ψ x) (hψB : ∀ x, ψ x ≤ 1)
    (g : Torus b.side → ColdTorusL2 b.side)
    (hg : ∀ z, g z =ᵐ[volume] fun x ↦ (coldLocalizedHeatFeature b.side h ψ x z : ℂ))
    (j : HardSphereEigenIndex (b.withParticles m) a) :
    let A := b.withParticles m
    let B := b.withParticles (m + 1)
    letI := completeSpace_hardSphereSector A a.val
    letI := completeSpace_hardSphereSector B a.val
    let D (z : Torus b.side) : HardSphereL2 B a.val →L[ℂ] HardSphereL2 A a.val :=
      hardSphereSmearedAnnihilationProduct b a.val m 1 (fun _ ↦ g z)
    let f := (hardSphereEigenbasis A a j).val.val
    ∃ U : Torus b.side → ℝ≥0∞, Measurable U ∧
      (∀ z, ENNReal.ofReal (‖(ContinuousLinearMap.adjoint (𝕜 := ℂ) (E := HardSphereL2 B a.val)
        (F := HardSphereL2 A a.val) (D z)) (hardSphereEigenbasis A a j)‖ ^ 2) ≤ U z) ∧
      (∫⁻ z, U z) = freeTorusHeatKernel b.side (h + h) 0 0 * (∫⁻ x, ENNReal.ofReal (ψ x)) +
        ∫⁻ X, ENNReal.ofReal (cutFieldSum A (fun x ↦ Real.sqrt (ψ x)) X) * ENNReal.ofReal (‖f X‖ ^ 2) := by
  intro A B D f
  let X := Configuration A
  let Y := Torus b.side
  let μ : Measure X := volume
  let ν : Measure Y := volume
  let e := hardSphereEigenbasis A a j
  obtain ⟨N, F, hN, hF, hFB, hFEq, hSym⟩ := exists_bounded_pointwiseSymmetric_hardSphereEigenbasis A a j
  let G (x z : Y) := coldLocalizedHeatFeature b.side h ψ x z
  have hG : Measurable (Function.uncurry G) := measurable_coldHeatFeature b.side h hψ
  have hGz (z : Y) : Measurable (fun x : Y ↦ G x z) :=
    hG.comp (measurable_id.prodMk measurable_const)
  have hG₀ (x z : Y) : 0 ≤ G x z := mul_nonneg (Real.sqrt_nonneg _) ENNReal.toReal_nonneg
  obtain ⟨C, hC, hHeat⟩ := exists_freeTorusHeatKernel_fixedSide_bound b.side hh
  have hGB (x z : Y) : G x z ≤ C.toReal := by
    have hR : Real.sqrt (ψ x) ≤ 1 := by simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt (hψB x)
    exact (mul_le_of_le_one_left ENNReal.toReal_nonneg hR).trans (ENNReal.toReal_mono hC (hHeat x z))
  let R (p : Y × Y) := ENNReal.ofReal (G p.1 p.2 ^ 2)
  let S (i : Fin m) (p : X × Y) := ENNReal.ofReal (G (p.1 i) p.2) * ENNReal.ofReal (‖F p.1‖ ^ 2)
  let U (z : Y) := (∫⁻ x : Y, R (x, z) ∂ν) + ∑ i : Fin m, ∫⁻ x : X, S i (x, z) ∂μ
  have hR : Measurable R := (hG.pow_const 2).ennreal_ofReal
  have hS (i : Fin m) : Measurable (S i) :=
    (hG.ennreal_ofReal.comp (((measurable_pi_apply i).comp measurable_fst).prodMk measurable_snd)).mul
      ((hF.norm.pow_const 2).ennreal_ofReal.comp measurable_fst)
  have hUR : Measurable (fun z : Y ↦ ∫⁻ x : Y, R (x, z) ∂ν) := hR.lintegral_prod_left'
  have hUS (i : Fin m) : Measurable (fun z : Y ↦ ∫⁻ x : X, S i (x, z) ∂μ) := (hS i).lintegral_prod_left'
  have hU : Measurable U := hUR.add (Finset.measurable_fun_sum _ fun i _ ↦ hUS i)
  have hNorm : (∫ Y : X, ‖F Y‖ ^ 2 ∂μ) = 1 := by
    have he : ‖f‖ = 1 := (hardSphereEigenbasis A a).orthonormal.norm_eq_one j
    have hSq : (fun x : X ↦ ‖f x‖ ^ 2) =ᵐ[μ] fun x ↦ ‖F x‖ ^ 2 :=
      hFEq.mono fun _ hx ↦ congrArg (fun c : ℂ ↦ ‖c‖ ^ 2) hx
    rw [← integral_congr_ae hSq, ← OAI.IndicatorStrong.norm_sq_integral f, he, one_pow]
  have hInt (z : Y) : Integrable (fun x : Y ↦ G x z) ν := by
    apply (integrable_const C.toReal).mono' (hGz z).aestronglyMeasurable
    exact Eventually.of_forall fun x ↦ by rw [Real.norm_of_nonneg (hG₀ x z)]; exact hGB x z
  have hInt2 (z : Y) : Integrable (fun x : Y ↦ G x z ^ 2) ν := by
    apply (integrable_const (C.toReal ^ 2)).mono' ((hGz z).pow_const 2).aestronglyMeasurable
    refine Eventually.of_forall fun x ↦ ?_
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (hG₀ x z) (hGB x z) 2
  have hSInt (i : Fin m) (z : Y) : Integrable (fun X : X ↦ G (X i) z * ‖F X‖ ^ 2) μ := by
    apply (integrable_const (C.toReal * N ^ 2)).mono'
      (((hGz z).comp (measurable_pi_apply i)).mul (hF.norm.pow_const 2)).aestronglyMeasurable
    refine Eventually.of_forall fun x ↦ ?_
    change ‖G (x i) z * ‖F x‖ ^ 2‖ ≤ _
    rw [Real.norm_of_nonneg (mul_nonneg (hG₀ (x i) z) (sq_nonneg _))]
    exact mul_le_mul (hGB (x i) z) (pow_le_pow_left₀ (norm_nonneg _) (hFB x) 2)
      (sq_nonneg _) ENNReal.toReal_nonneg
  refine ⟨U, hU, ?_, ?_⟩
  · intro z
    have hBound := singletonCreation_adjoint_norm_sq_le_ring_add_strings b m a (g z) (hGz z)
      (fun x ↦ hG₀ x z) ENNReal.toReal_nonneg (fun x ↦ hGB x z) (hg z) e F hF hN hFB hFEq hSym
    refine (ENNReal.ofReal_le_ofReal hBound).trans ?_
    have hGInt₀ : 0 ≤ ∫ x : Y, G x z ∂ν := integral_nonneg fun x ↦ hG₀ x z
    have hSInt₀ (i : Fin m) : 0 ≤ ∫ X : X, G (X i) z * ‖F X‖ ^ 2 ∂μ :=
      integral_nonneg fun X ↦ mul_nonneg (hG₀ (X i) z) (sq_nonneg _)
    have hCol : ENNReal.ofReal (∫ x : Y, G x z ∂ν) ≤ 1 := by
      rw [ofReal_integral_eq_lintegral_ofReal (hInt z) (Eventually.of_forall fun x ↦ hG₀ x z)]
      exact lintegral_coldLocalizedHeatFeature_col_le_one b.side hh hψB z
    change ENNReal.ofReal ((∫ x : Y, G x z ^ 2 ∂ν) * (∫ X : X, ‖F X‖ ^ 2 ∂μ) +
      ∑ i : Fin m, (∫ x : Y, G x z ∂ν) * (∫ X : X, G (X i) z * ‖F X‖ ^ 2 ∂μ)) ≤ U z
    rw [hNorm, mul_one, ENNReal.ofReal_add (integral_nonneg fun _ ↦ sq_nonneg _) (Finset.sum_nonneg
      fun i _ ↦ mul_nonneg hGInt₀ (hSInt₀ i)), ENNReal.ofReal_sum_of_nonneg
      (fun i _ ↦ mul_nonneg hGInt₀ (hSInt₀ i)),
      ofReal_integral_eq_lintegral_ofReal (hInt2 z) (Eventually.of_forall fun _ ↦ sq_nonneg _)]
    apply add_le_add le_rfl
    apply Finset.sum_le_sum
    intro i _
    rw [ENNReal.ofReal_mul hGInt₀, ofReal_integral_eq_lintegral_ofReal (hSInt i z)
      (Eventually.of_forall fun X ↦ mul_nonneg (hG₀ (X i) z) (sq_nonneg _))]
    have hProd (X : X) : ENNReal.ofReal (G (X i) z * ‖F X‖ ^ 2) = S i (X, z) :=
      ENNReal.ofReal_mul (hG₀ (X i) z)
    simp_rw [hProd]
    exact mul_le_of_le_one_left' hCol
  · change (∫⁻ z : Y, (∫⁻ x : Y, R (x, z) ∂ν) + ∑ i : Fin m, (∫⁻ x : X, S i (x, z) ∂μ) ∂ν) = _
    rw [lintegral_add_left hUR, lintegral_finsetSum _ (fun i _ ↦ hUS i), ← lintegral_prod_symm' R hR]
    rw [show (∫⁻ p : Y × Y, R p ∂ν.prod ν) =
        freeTorusHeatKernel b.side (h + h) 0 0 * (∫⁻ x, ENNReal.ofReal (ψ x)) from
      lintegral_coldLocalizedHeatFeature_sq b.side hh hψ hψ₀]
    apply congrArg ((freeTorusHeatKernel b.side (h + h) 0 0 * (∫⁻ x, ENNReal.ofReal (ψ x))) + ·)
    have hRow (i : Fin m) : (∫⁻ z : Y, ∫⁻ x : X, S i (x, z) ∂μ ∂ν) =
        ∫⁻ x : X, ENNReal.ofReal (Real.sqrt (ψ (x i))) * ENNReal.ofReal (‖F x‖ ^ 2) ∂μ := by
      rw [← lintegral_prod_symm' _ (hS i), lintegral_prod _ (hS i).aemeasurable]
      apply lintegral_congr
      intro x
      have hZ : Measurable (fun z : Y ↦ ENNReal.ofReal (G (x i) z)) :=
        hG.ennreal_ofReal.comp (measurable_const.prodMk measurable_id)
      change (∫⁻ z : Y, ENNReal.ofReal (G (x i) z) * ENNReal.ofReal (‖F x‖ ^ 2) ∂ν) = _
      rw [lintegral_mul_const _ hZ, lintegral_coldLocalizedHeatFeature_row b.side hh ψ]
    simp_rw [hRow]
    have hMeasSub (i : Fin m) : Measurable (fun x : X ↦
        ENNReal.ofReal (Real.sqrt (ψ (x i))) * ENNReal.ofReal (‖F x‖ ^ 2)) :=
      (((Real.continuous_sqrt.measurable.comp hψ).comp (measurable_pi_apply i)).ennreal_ofReal).mul
        (hF.norm.pow_const 2).ennreal_ofReal
    rw [← lintegral_finsetSum _ (fun i _ ↦ hMeasSub i)]
    apply lintegral_congr_ae
    filter_upwards [hFEq] with x hx
    change f x = F x at hx
    rw [hx, cutFieldSum, ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ Real.sqrt_nonneg _), Finset.sum_mul]

/-- The anti-normal endpoint in the affine arc moment, with the common
full-sector partition denominator. -/
def coldSmearedProductAntiNormalMoment (b : Box) (m k : ℕ) (a : {a : ℝ // 0 < a})
    (T : Temperature) (g : Fin k → ColdTorusL2 b.side) : ℝ :=
  let A := b.withParticles m
  let B := b.withParticles (m + k)
  letI := completeSpace_hardSphereSector A a.val
  letI := completeSpace_hardSphereSector B a.val
  let D : HardSphereL2 B a.val →L[ℂ] HardSphereL2 A a.val :=
    hardSphereSmearedAnnihilationProduct b a.val m k g
  let D' := ContinuousLinearMap.adjoint (𝕜 := ℂ) (E := HardSphereL2 B a.val) (F := HardSphereL2 A a.val) D
  (∑' j, boltzmannWeight (hardSphereEigenenergy A a) T j * ‖D' (hardSphereEigenbasis A a j)‖ ^ 2) /
    partitionFunction (hardSphereEigenenergy B a) T

theorem coldSmearedProductAffineMoment_eq_normal_add_antiNormal (b : Box) (m k : ℕ)
    (a : {a : ℝ // 0 < a}) (T : Temperature) (s : ℝ) (g : Fin k → ColdTorusL2 b.side) :
    coldSmearedProductAffineMoment b m k a T s g =
      (1 - s / T.val⁻¹) * coldSmearedProductNormalMoment b m k a T g +
        (s / T.val⁻¹) * coldSmearedProductAntiNormalMoment b m k a T g := rfl

private theorem ofReal_tsum_div_le {J : Type*} {Z : ℝ} (hZ : 0 < Z)
    {w f : J → ℝ} (hw : ∀ j, 0 ≤ w j) (hf : ∀ j, 0 ≤ f j) :
    ENNReal.ofReal ((∑' j, w j * f j) / Z) ≤
      (ENNReal.ofReal Z)⁻¹ * (∑' j, ENNReal.ofReal (w j) * ENNReal.ofReal (f j)) := by
  by_cases hS : Summable (fun j ↦ w j * f j)
  · rw [ENNReal.ofReal_div_of_pos hZ, ENNReal.ofReal_tsum_of_nonneg
        (fun j ↦ mul_nonneg (hw j) (hf j)) hS, div_eq_mul_inv, mul_comm]
    exact le_of_eq (congrArg ((ENNReal.ofReal Z)⁻¹ * ·) (tsum_congr fun j ↦ ENNReal.ofReal_mul (hw j)))
  · rw [tsum_eq_zero_of_not_summable hS, zero_div, ENNReal.ofReal_zero]
    exact bot_le

set_option maxHeartbeats 2400000 in
set_option synthInstance.maxHeartbeats 200000 in
/-- After integration of its physical heat column, the singleton
anti-normal Gibbs contribution is bounded by the heat return mass and
the bath cut expectation of the row profile. Both use the exact
bath-to-full partition-function ratio. -/
theorem exists_coldSmearedProductAntiNormalMoment_singleton_measurable_bound
    (b : Box) (m : ℕ) (a : {a : ℝ // 0 < a}) (T : Temperature)
    (hZA : 0 < interactionPartitionFunction (b.withParticles m) (.hardSphere a) T)
    (hZB : 0 < interactionPartitionFunction (b.withParticles (m + 1)) (.hardSphere a) T)
    {h : ℝ} (hh : 0 < h) {ψ : Torus b.side → ℝ} (hψ : Measurable ψ)
    (hψ₀ : ∀ x, 0 ≤ ψ x) (hψB : ∀ x, ψ x ≤ 1)
    (g : Torus b.side → ColdTorusL2 b.side)
    (hg : ∀ z, g z =ᵐ[volume] fun x ↦ (coldLocalizedHeatFeature b.side h ψ x z : ℂ)) :
    let A := b.withParticles m
    let B := b.withParticles (m + 1)
    ∃ H : Torus b.side → ℝ≥0∞, Measurable H ∧
      (∀ z, ENNReal.ofReal (coldSmearedProductAntiNormalMoment b m 1 a T (fun _ ↦ g z)) ≤ H z) ∧
      (∫⁻ z, H z) = ((ENNReal.ofReal (interactionPartitionFunction B (.hardSphere a) T))⁻¹ *
        ENNReal.ofReal (interactionPartitionFunction A (.hardSphere a) T)) *
        (freeTorusHeatKernel b.side (h + h) 0 0 * (∫⁻ x, ENNReal.ofReal (ψ x)) +
          ∫⁻ X, ENNReal.ofReal (cutFieldSum A (fun x ↦ Real.sqrt (ψ x)) X)
          ∂canonicalCutLaw A (.hardSphere a) T) := by
  intro A B
  have : CompleteSpace (HardSphereL2 A a.val) := completeSpace_hardSphereSector A a.val
  have : CompleteSpace (HardSphereL2 B a.val) := completeSpace_hardSphereSector B a.val
  let Y := Torus b.side
  let E := HardSphereEigenIndex A a
  let : Countable E := countable_hardSphereEigenIndex A a
  let D (z : Y) : HardSphereL2 B a.val →L[ℂ] HardSphereL2 A a.val :=
    hardSphereSmearedAnnihilationProduct b a.val m 1 (fun _ ↦ g z)
  let N (z : Y) (j : E) := ‖(ContinuousLinearMap.adjoint (𝕜 := ℂ) (E := HardSphereL2 B a.val)
    (F := HardSphereL2 A a.val) (D z)) (hardSphereEigenbasis A a j)‖ ^ 2
  let W := boltzmannWeight (hardSphereEigenenergy A a) T
  let Z_A := ENNReal.ofReal (interactionPartitionFunction A (.hardSphere a) T)
  let Z_B := ENNReal.ofReal (interactionPartitionFunction B (.hardSphere a) T)
  let R := freeTorusHeatKernel b.side (h + h) 0 0 * (∫⁻ x, ENNReal.ofReal (ψ x))
  let G := cutFieldSum A (fun x ↦ Real.sqrt (ψ x))
  let Q (j : E) := ∫⁻ X, ENNReal.ofReal (G X) * ENNReal.ofReal (‖(hardSphereEigenbasis A a j).val.val X‖ ^ 2)
  choose U hUm hUb hUeq using fun j : E ↦
    exists_singletonAntiHeat_smearedNorm_measurable_bound b m a hh hψ hψ₀ hψB g hg j
  have hU (j : E) : Measurable (fun z : Y ↦ ENNReal.ofReal (W j) * U j z) := (hUm j).const_mul _
  have hSum : Measurable (fun z : Y ↦ ∑' j : E, ENNReal.ofReal (W j) * U j z) := Measurable.tsum hU
  have hW (j : E) : 0 ≤ W j := (boltzmannWeight_pos (hardSphereEigenenergy A a) T j).le
  have hPart : (∑' j : E, ENNReal.ofReal (W j)) = Z_A :=
    (ENNReal.ofReal_tsum_of_nonneg hW (hardSphereBoltzmannTrace A a T).1).symm
  have hG : Measurable G := Finset.measurable_fun_sum _ fun i _ ↦
    (Real.continuous_sqrt.measurable.comp hψ).comp (measurable_pi_apply i)
  have hG₀ (X) : 0 ≤ G X := Finset.sum_nonneg fun i _ ↦ Real.sqrt_nonneg _
  have hGB (X) : G X ≤ (m : ℝ) := by
    change (∑ i : Fin m, Real.sqrt (ψ (X i))) ≤ _
    calc
      _ ≤ ∑ _ : Fin m, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ by
        simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt (hψB (X i))
      _ = _ := by simp
  have hGS (σ : Equiv.Perm (Fin A.particles)) (X : Configuration A) :
      G (relabelConfiguration A σ X) = G X := by
    change (∑ i, Real.sqrt (ψ (relabelConfiguration A σ X i))) = _
    simp only [relabelConfiguration_apply]
    exact Equiv.sum_comp σ fun i ↦ Real.sqrt (ψ (X i))
  have hDiag := canonicalCutLaw_lintegral_ofReal_eq_hardSphere_weightedPositionTrace A a T hZA hG hG₀ hGB hGS
  refine ⟨fun z ↦ Z_B⁻¹ * (∑' j : E, ENNReal.ofReal (W j) * U j z), hSum.const_mul _, ?_, ?_⟩
  · intro z
    change ENNReal.ofReal ((∑' j : E, W j * N z j) / interactionPartitionFunction B (.hardSphere a) T) ≤ _
    refine (ofReal_tsum_div_le hZB hW (fun j ↦ sq_nonneg _)).trans ?_
    exact mul_le_mul' le_rfl (ENNReal.tsum_le_tsum fun j ↦ mul_le_mul' le_rfl (hUb j z))
  · calc
      _ = Z_B⁻¹ * (∑' j : E, ENNReal.ofReal (W j) * (R + Q j)) := by
        rw [lintegral_const_mul _ hSum, lintegral_tsum (fun j ↦ (hU j).aemeasurable)]
        apply congrArg (Z_B⁻¹ * ·)
        exact tsum_congr fun j ↦ (lintegral_const_mul _ (hUm j)).trans
          (congrArg (ENNReal.ofReal (W j) * ·) (hUeq j))
      _ = _ := by
        have hQS : (∑' j : E, ENNReal.ofReal (W j) * Q j) =
            Z_A * (∫⁻ X, ENNReal.ofReal (G X) ∂canonicalCutLaw A (.hardSphere a) T) := hDiag.symm
        simp_rw [mul_add]
        rw [ENNReal.tsum_add, ENNReal.tsum_mul_right, hPart, hQS, ← mul_add, ← mul_assoc, mul_add]

/-- The one-mark anti-normal coefficient bounded by the bath cut and the
localized one-particle heat return. -/
theorem lintegral_coldSmearedProductAntiNormalMoment_singleton_le_canonicalCut
    (b : Box) (m : ℕ) (a : {a : ℝ // 0 < a}) (T : Temperature)
    (hZA : 0 < interactionPartitionFunction (b.withParticles m) (.hardSphere a) T)
    (hZB : 0 < interactionPartitionFunction (b.withParticles (m + 1)) (.hardSphere a) T)
    {h : ℝ} (hh : 0 < h) {ψ : Torus b.side → ℝ} (hψ : Measurable ψ)
    (hψ₀ : ∀ x, 0 ≤ ψ x) (hψB : ∀ x, ψ x ≤ 1)
    (g : Torus b.side → ColdTorusL2 b.side)
    (hg : ∀ z, g z =ᵐ[volume] fun x ↦ (coldLocalizedHeatFeature b.side h ψ x z : ℂ)) :
    let A := b.withParticles m
    let B := b.withParticles (m + 1)
    (∫⁻ z : Torus b.side,
      ENNReal.ofReal (coldSmearedProductAntiNormalMoment b m 1 a T (fun _ ↦ g z))) ≤
      ((ENNReal.ofReal (interactionPartitionFunction B (.hardSphere a) T))⁻¹ *
        ENNReal.ofReal (interactionPartitionFunction A (.hardSphere a) T)) *
        (freeTorusHeatKernel b.side (h + h) 0 0 * (∫⁻ x, ENNReal.ofReal (ψ x)) +
          ∫⁻ X, ENNReal.ofReal (cutFieldSum A (fun x ↦ Real.sqrt (ψ x)) X)
          ∂canonicalCutLaw A (.hardSphere a) T) := by
  obtain ⟨H, _, hH, hEq⟩ :=
    exists_coldSmearedProductAntiNormalMoment_singleton_measurable_bound b m a T hZA hZB hh hψ hψ₀ hψB g hg
  exact (lintegral_mono hH).trans_eq hEq

end
end BoseEinstein
