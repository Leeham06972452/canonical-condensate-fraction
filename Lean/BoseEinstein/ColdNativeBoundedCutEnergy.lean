import BoseEinstein.CuttingCanonicalEigenjets
import BoseEinstein.ColdNativePositiveCutEnergy
import BoseEinstein.CanonicalBoundedTranslationCovariance

/-! # Weak localization identities for the bounded-repulsion Gibbs sector -/

namespace BoseEinstein

open MeasureTheory
open scoped ComplexConjugate ENNReal InnerProductSpace

open private formCoordinateIsometry formCoordinate kineticFormEmbedding_formCoordinate
  from BoseEinstein.FormCompact
open private canonicalBoundedForm canonicalBoundedForm_jet canonicalBoundedForm_wave
  from BoseEinstein.CanonicalBoundedTranslationCovariance
open private coldCutFieldSum_mem_Icc measurable_coldCutPartial from BoseEinstein.ColdCutProbeEnergy
open private coldPositiveCutPartial_sq_le from BoseEinstein.ColdNativePositiveCutEnergy

noncomputable section

set_option maxHeartbeats 1600000 in
/-- The physical jet pairing of an operator-domain state with any form-domain
test is the free Hamiltonian pairing on the corresponding bosonic waves. -/
theorem gradientPair_eq_freeHamiltonian_pair (b : Box) (v : Interaction)
    (u w : hilbertFormDomain b v) (hu : formEmbedding b v u ∈ (freeHamiltonian b).domain) :
    (∑ p : Direction b, ⟪(hilbertJetEquiv b u.val).2 p, (hilbertJetEquiv b w.val).2 p⟫_ℂ) =
      ⟪freeHamiltonian b ⟨formEmbedding b v u, hu⟩, formEmbedding b v w⟫_ℂ := by
  let JL := formEmbedding b v
  let y : (freeHamiltonian b).domain := ⟨JL u, hu⟩
  let B := (occupationBasis b).repr
  let J := formCoordinateIsometry b v
  let e (i : Occupation b.particles) := occupationKineticEnergy b.side i
  have hE (i : Occupation b.particles) : 0 < e i + 1 :=
    add_pos_of_nonneg_of_pos (occupationKineticEnergy_nonneg b.side i) zero_lt_one
  have hCoord (x : hilbertFormDomain b v) (i : Occupation b.particles) :
      J x i = (Real.sqrt (e i + 1) : ℂ) * B (JL x) i := by
    have h := repr_kineticFormEmbedding b (formCoordinate b v x) i
    rw [kineticFormEmbedding_formCoordinate] at h
    change B (JL x) i = ((Real.sqrt (e i + 1))⁻¹ : ℝ) * J x i at h
    rw [h, Complex.ofReal_inv, ← mul_assoc,
      mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (hE i)).ne'), one_mul]
  have hForm : ⟪J u, J w⟫_ℂ = ⟪freeHamiltonian b y + JL u, JL w⟫_ℂ := by
    rw [← B.inner_map_map, lp.inner_eq_tsum, lp.inner_eq_tsum]
    apply tsum_congr
    intro i
    rw [hCoord, hCoord]
    have hFree : B (freeHamiltonian b y) i = (e i : ℂ) * B (JL u) i := by
      simpa only [smul_eq_mul] using repr_freeHamiltonian_apply b y i
    simp only [RCLike.inner_apply, map_add, lp.coeFn_add, Pi.add_apply, hFree, map_mul, Complex.conj_ofReal]
    have hSq : (Real.sqrt (e i + 1) : ℂ) * (Real.sqrt (e i + 1) : ℂ) = (e i : ℂ) + 1 := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hE i).le, Complex.ofReal_add, Complex.ofReal_one]
    calc
      _ = ((Real.sqrt (e i + 1) : ℂ) * (Real.sqrt (e i + 1) : ℂ)) *
          (B (JL w) i * conj (B (JL u) i)) := by ring
      _ = _ := by rw [hSq]; ring
  rw [J.inner_map_map, inner_add_left] at hForm
  have hHilbert := hilbertJet_inner u.val w.val
  change ⟪u, w⟫_ℂ = ⟪JL u, JL w⟫_ℂ +
    ∑ p : Direction b, ⟪(hilbertJetEquiv b u.val).2 p, (hilbertJetEquiv b w.val).2 p⟫_ℂ at hHilbert
  rw [hHilbert] at hForm
  change _ = ⟪freeHamiltonian b y, JL w⟫_ℂ
  exact add_left_cancel (hForm.trans (add_comm _ _))

private theorem sqrtPairEnergy_inner_eq_pair (b : Box) (v : Interaction) (f g : ConfigurationL2 b) :
    ⟪sqrtPairEnergyOperator b v f, sqrtPairEnergyOperator b v g⟫_ℂ =
      ⟪pairInteractionOperator b v f, g⟫_ℂ := by
  rw [L2.inner_def, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [sqrtPairEnergyOperator_ae_eq b v f, sqrtPairEnergyOperator_ae_eq b v g,
    pairInteractionOperator_ae_eq b v f] with X hf hg hp
  rw [RCLike.inner_apply, RCLike.inner_apply, hf, hg, hp, map_mul, map_mul,
    Complex.conj_ofReal, Complex.conj_ofReal]
  have hSq : (Real.sqrt (v.pairEnergy b X) : ℂ) * (Real.sqrt (v.pairEnergy b X) : ℂ) =
      (v.pairEnergy b X : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (v.pairEnergy_nonneg b X)]
  rw [← hSq]
  ring

set_option maxHeartbeats 950000 in
/-- The bounded-sector weak eigenform equation holds for the actual
kinetic and pair forms together. -/
theorem boundedEigenform_weakEq (b : Box) (v : BoundedRepulsion) (i : BoundedEigenIndex b v)
    (w : hilbertFormDomain b (.bounded v)) :
    let u := boundedEigenJet b v i
    let z := hilbertJetEquiv b w.val
    (∑ p : Direction b, ⟪u.2 p, z.2 p⟫_ℂ) +
      ⟪sqrtPairEnergyOperator b (.bounded v) u.1, sqrtPairEnergyOperator b (.bounded v) z.1⟫_ℂ =
      (boundedEigenenergy b v i : ℂ) * ⟪u.1, z.1⟫_ℂ := by
  intro u z
  let f := canonicalBoundedForm b v i
  let J := formEmbedding b (.bounded v)
  have hf : J f = boundedEigenbasis b v i := canonicalBoundedForm_wave b v i
  have hDom : J f ∈ (freeHamiltonian b).domain := hf ▸ boundedEigenbasis_mem_boundedHamiltonianDomain b v i
  have hK := gradientPair_eq_freeHamiltonian_pair b (.bounded v) f w hDom
  rw [canonicalBoundedForm_jet] at hK
  rw [hK, sqrtPairEnergy_inner_eq_pair]
  change ⟪freeHamiltonian b ⟨J f, hDom⟩, J w⟫_ℂ +
    ⟪bosonicPairOperator b (.bounded v) (J f), J w⟫_ℂ =
    (boundedEigenenergy b v i : ℂ) * ⟪J f, J w⟫_ℂ
  let ψ : (boundedHamiltonian b v).domain := ⟨J f, hDom⟩
  have hEigen : boundedHamiltonian b v ψ = (boundedEigenenergy b v i : ℂ) • J f := by
    have hh : ψ = ⟨boundedEigenbasis b v i, boundedEigenbasis_mem_boundedHamiltonianDomain b v i⟩ := Subtype.ext hf
    rw [hh, hf]
    exact boundedHamiltonian_boundedEigenbasis b v i
  calc
    _ = ⟪boundedHamiltonian b v ψ, J w⟫_ℂ := (inner_add_left (𝕜 := ℂ)
      (freeHamiltonian b ⟨J f, hDom⟩) (bosonicPairOperator b (.bounded v) (J f)) (J w)).symm
    _ = _ := by
      rw [hEigen, inner_smul_left (𝕜 := ℂ) (J f) (J w) (boundedEigenenergy b v i : ℂ), Complex.conj_ofReal]

private theorem sqrtPairEnergy_commute_realMultiplier (b : Box) (v : Interaction)
    (g : Configuration b → ℝ) (hg : MemLp (fun X ↦ (g X : ℂ)) ∞ volume) (f : ConfigurationL2 b) :
    sqrtPairEnergyOperator b v (boundedRealMultiplication g hg f) =
      boundedRealMultiplication g hg (sqrtPairEnergyOperator b v f) := by
  apply Lp.ext
  filter_upwards [boundedRealMultiplication_ae g hg f, sqrtPairEnergyOperator_ae_eq b v f,
    sqrtPairEnergyOperator_ae_eq b v (boundedRealMultiplication g hg f),
    boundedRealMultiplication_ae g hg (sqrtPairEnergyOperator b v f)] with X h₁ h₂ h₃ h₄
  rw [h₃, h₄, h₁, h₂]
  ring

set_option maxHeartbeats 1500000 in
/-- Bounded interactions commute with the cutoff, so the exact localized
energy increment still consists of the squared cutoff derivatives. -/
theorem boundedEigenform_cutoffEnergy_eq (b : Box) (v : BoundedRepulsion) (i : BoundedEigenIndex b v)
    (g : Configuration b → ℝ) (hg : MemLp (fun X ↦ (g X : ℂ)) ∞ volume)
    (D : Direction b → ConfigurationL2 b →L[ℂ] ConfigurationL2 b)
    (U V : hilbertFormDomain b (.bounded v)) :
    let u := boundedEigenJet b v i
    let C := boundedRealMultiplication g hg
    let U' := hilbertJetEquiv b U.val
    let V' := hilbertJetEquiv b V.val
    U'.1 = C u.1 →
    (∀ p, U'.2 p = C (u.2 p) + D p u.1) →
    V'.1 = C (C u.1) →
    (∀ p, V'.2 p = C (C (u.2 p)) + (2 : ℂ) • C (D p u.1)) →
    quadraticEnergy b (.bounded v) U' =
      boundedEigenenergy b v i * ‖U'.1‖ ^ 2 + ∑ p, ‖D p u.1‖ ^ 2 := by
  intro u C U' V' hU hGrad hV hSqGrad
  let P := sqrtPairEnergyOperator b (.bounded v)
  let X (p : Option (Direction b)) := p.elim (P u.1) u.2
  let Y (p : Option (Direction b)) := p.elim (0 : ConfigurationL2 b →L[ℂ] ConfigurationL2 b) D
  have hWeak := boundedEigenform_weakEq b v i V
  change (∑ p : Direction b, ⟪u.2 p, V'.2 p⟫_ℂ) + ⟪P u.1, P V'.1⟫_ℂ =
    (boundedEigenenergy b v i : ℂ) * ⟪u.1, V'.1⟫_ℂ at hWeak
  rw [hV, sqrtPairEnergy_commute_realMultiplier, sqrtPairEnergy_commute_realMultiplier] at hWeak
  simp only [hSqGrad] at hWeak
  have hWeak' : (∑ p, ⟪X p, C (C (X p)) + (2 : ℂ) • C (Y p u.1)⟫_ℂ) =
      (boundedEigenenergy b v i : ℂ) * ⟪u.1, C (C u.1)⟫_ℂ := by
    rw [Fintype.sum_option]
    simp only [X, Y, Option.elim_none, Option.elim_some, zero_apply, map_zero, smul_zero, add_zero]
    exact (add_comm _ _).trans hWeak
  have h := cutoffEnergy_eq_of_weakEigenform C (isSelfAdjoint_boundedRealMultiplication g hg)
    Y u.1 X (boundedEigenenergy b v i) hWeak'
  rw [Fintype.sum_option, Fintype.sum_option] at h
  simp only [X, Y, Option.elim_none, Option.elim_some, zero_apply, add_zero,
    norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), zero_add] at h
  rw [quadraticEnergy, ← norm_sqrtPairEnergyOperator_sq, hU]
  simp_rw [hGrad]
  rw [sqrtPairEnergy_commute_realMultiplier b (.bounded v) g hg]
  exact (add_comm _ _).trans h

local notation "smoothOrder" => ((⊤ : ℕ∞) : WithTop ℕ∞)

set_option maxHeartbeats 1500000 in
/-- The exact bounded-sector localization identity for a smooth
configuration-space multiplier. -/
theorem boundedEigenform_smoothCutoff_energy_eq (b : Box) (v : BoundedRepulsion) (i : BoundedEigenIndex b v)
    (g : Configuration b → ℝ) (hg : MemLp (fun X ↦ (g X : ℂ)) ∞ volume)
    (d : Direction b → Configuration b → ℝ) (hd : ∀ p, MemLp (fun X ↦ (d p X : ℂ)) ∞ volume)
    (hSmooth : ContDiff ℝ smoothOrder (fun X : LiftedConfiguration b ↦ (g (projectConfiguration b X) : ℂ)))
    (hDer : ∀ p X, coordinateDerivative b (fun Y ↦ (g Y : ℂ)) p X = (d p X : ℂ))
    (hSym : ∀ (σ : Equiv.Perm (Fin b.particles)) (X : Configuration b), g (relabelConfiguration b σ X) = g X) :
    let u := boundedEigenJet b v i
    let U := multiplyFormJet b g hg d hd u
    quadraticEnergy b (.bounded v) U =
      boundedEigenenergy b v i * ‖U.1‖ ^ 2 + ∑ p : Direction b,
        ‖boundedRealMultiplication (d p) (hd p) u.1‖ ^ 2 := by
  intro u U
  let M := multiplyHilbertForm b (.bounded v) g hg d hd hSmooth hDer hSym
  let F := canonicalBoundedForm b v i
  let C := boundedRealMultiplication g hg
  let D (p : Direction b) := boundedRealMultiplication (d p) (hd p)
  have hU : hilbertJetEquiv b (M F).val = U := by
    rw [show hilbertJetEquiv b (M F).val = multiplyFormJet b g hg d hd (hilbertJetEquiv b F.val) from
      hilbertJetEquiv_multiplyHilbertForm b (.bounded v) g hg d hd hSmooth hDer hSym F, canonicalBoundedForm_jet]
  have hV : hilbertJetEquiv b (M (M F)).val = multiplyFormJet b g hg d hd U := by
    rw [show hilbertJetEquiv b (M (M F)).val = multiplyFormJet b g hg d hd (hilbertJetEquiv b (M F).val) from
      hilbertJetEquiv_multiplyHilbertForm b (.bounded v) g hg d hd hSmooth hDer hSym (M F), hU]
  have hComm (p : Direction b) (f : ConfigurationL2 b) : D p (C f) = C (D p f) := by
    apply Lp.ext
    filter_upwards [boundedRealMultiplication_comp_apply_ae (d p) g (hd p) hg f,
      boundedRealMultiplication_comp_apply_ae g (d p) hg (hd p) f] with X hL hR
    rw [hL, hR, mul_comm (d p X) (g X)]
  have h := boundedEigenform_cutoffEnergy_eq b v i g hg D (M F) (M (M F))
  dsimp only at h
  rw [hU, hV] at h
  apply h rfl (fun _ ↦ rfl) rfl
  intro p
  change C (C (u.2 p) + D p u.1) + D p (C u.1) =
    C (C (u.2 p)) + (2 : ℂ) • C (D p u.1)
  rw [map_add, hComm, add_assoc, two_smul]

set_option maxHeartbeats 1650000 in
/-- The bounded-repulsion positive-cut form has the same local kinetic
cost as the hard-sphere form. -/
theorem quadraticEnergy_bounded_positiveCut_le (b : Box) (v : BoundedRepulsion) (i : BoundedEigenIndex b v)
    {η : Torus b.side → ℝ} (hm : Measurable η) (hη : ContDiff ℝ smoothOrder (coldProbeLift b.side η))
    (hrange : ∀ x, η x ∈ Set.Icc (0 : ℝ) 1) {K : ℝ} (hK₀ : 0 ≤ K)
    (hK : ∀ x, (∑ j, coldProbePartial b.side η j x ^ 2) ≤ K) {t : ℝ} (ht : 0 ≤ t) :
    let S := cutFieldSum b (fun x ↦ η x ^ 2)
    let g := cutFieldMultiplier b (fun x ↦ η x ^ 2) t
    let U := multiplyFormJet b g (coldPositiveCutMultiplier_memLp b hm hrange ht) (coldCutPartial b η (-t))
      (coldPositiveCutPartial_memLp b hm hη hrange hK₀ hK ht) (boundedEigenJet b v i)
    quadraticEnergy b (.bounded v) U ≤ boundedEigenenergy b v i * ‖U.1‖ ^ 2 +
      (t ^ 2 * K) * ∫ X, S X * ‖U.1 X‖ ^ 2 := by
  intro S g U
  let d := coldCutPartial b η (-t)
  let hg := coldPositiveCutMultiplier_memLp b hm hrange ht
  let hd := coldPositiveCutPartial_memLp b hm hη hrange hK₀ hK ht
  let u := boundedEigenJet b v i
  have hSym (σ : Equiv.Perm (Fin b.particles)) (X : Configuration b) :
      g (relabelConfiguration b σ X) = g X := by simp only [g, cutFieldMultiplier, cutFieldSum_relabel]
  have hSmooth : ContDiff ℝ smoothOrder (fun X : LiftedConfiguration b ↦ (g (projectConfiguration b X) : ℂ)) := by
    simpa only [neg_neg] using contDiff_coldCutMultiplier b hη (-t)
  have hDeriv (p : Direction b) (X : Configuration b) :
      coordinateDerivative b (fun x ↦ (g x : ℂ)) p X = (d p X : ℂ) := by
    simpa only [neg_neg] using coordinateDerivative_coldCutMultiplier b hη (-t) p X
  rw [boundedEigenform_smoothCutoff_energy_eq b v i g hg d hd hSmooth hDeriv hSym]
  apply add_le_add_right
  simp_rw [norm_sq_boundedRealMultiplication_eq_integral]
  have hI (p : Direction b) : Integrable (fun X ↦ d p X ^ 2 * ‖u.1 X‖ ^ 2) :=
    integrable_weighted_norm_sq _ ((measurable_coldCutPartial b hm hη (-t) p).pow_const 2)
      (fun _ ↦ sq_nonneg _) (coldPositiveCutPartial_sq_le b hrange hK₀ hK ht p) _
  rw [← integral_finsetSum _ (fun p _ ↦ hI p), ← integral_const_mul]
  have hR : Integrable (fun X ↦ S X * ‖U.1 X‖ ^ 2) :=
    integrable_weighted_norm_sq _ (measurable_cutFieldSum b (hm.pow_const 2))
      (fun X ↦ (coldCutFieldSum_mem_Icc b hrange X).1) (fun X ↦ (coldCutFieldSum_mem_Icc b hrange X).2) _
  refine integral_mono_ae (integrable_finsetSum _ (fun p _ ↦ hI p)) (hR.const_mul _) ?_
  have hWave : U.1 =ᵐ[volume] (fun X ↦ (g X : ℂ) * u.1 X) :=
    boundedRealMultiplication_ae _ hg u.1
  filter_upwards [hWave] with X hX
  simp only [← Finset.sum_mul, hX, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  calc
    _ ≤ ((t ^ 2 * K) * S X * g X ^ 2) * ‖u.1 X‖ ^ 2 := by
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      simpa only [neg_sq, neg_neg] using sum_coldCutPartial_sq_le b η hK (-t) X
    _ = _ := by ring

end
end BoseEinstein
