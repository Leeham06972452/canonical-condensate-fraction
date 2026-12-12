import BoseEinstein.StaticProbeBoundedSpectralResolution
import BoseEinstein.StaticProbeGibbsState

/-! The exact normalized Gibbs state of the bounded repulsive probe. -/
namespace BoseEinstein

open MeasureTheory Filter Set
open OAI.HardSphere
open scoped ENNReal Topology InnerProductSpace ComplexConjugate

open private lintegral_staticProbeCut_eq_occupationTrace from BoseEinstein.StaticProbeSpectralTrace
open private occupationTrace_cut_eq_weightedEigenTrace from BoseEinstein.SparseFieldTimeCutTrace
open private staticProbeLoopMass_pos_lt_top from BoseEinstein.StaticProbeGibbsState

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-- The actual weighted cut agrees with the diagonal of the spectral Gibbs
operator for every bounded nonnegative symmetric squared multiplier. -/
theorem lintegral_staticProbeBoundedCut_eq_weightedSpectralTrace
    (b : Box) (v : BoundedRepulsion) (T : Temperature) {w : Torus b.side → ℝ} (hw : Measurable w)
    (hw₀ : ∀ x, 0 ≤ w x) {g : Configuration b → ℝ} (hg : Measurable g) (hg₀ : ∀ X, 0 ≤ g X)
    {L : ℝ} (hL : ∀ X, g X ≤ L) (hLp : MemLp (fun X ↦ (g X : ℂ)) ∞ volume)
    (hSym : ∀ (σ : Equiv.Perm (Fin b.particles)) X, g (relabelConfiguration b σ X) = g X) :
    let ht := half_pos (inv_pos.mpr T.property)
    ∀ {I : Type} (B : HilbertBasis I ℂ (BosonicL2 b)) (E : I → ℝ),
    (∀ i, staticProbeBoundedHeat b v hw hw₀ ht (B i) = (Real.exp (-(T.val⁻¹ / 2) * E i) : ℂ) • B i) →
    (∫⁻ p, ENNReal.ofReal (g p.2.1.1 ^ 2) ∂canonicalStaticFieldLoopMeasure b (.bounded v) T w (-1)) =
      ∑' i, ENNReal.ofReal (boltzmannWeight E T i * ∫ X, g X ^ 2 * ‖(B i).val X‖ ^ 2) := by
  intro ht I B E hEigen
  let _ : CompleteSpace (BosonicL2 b) := (isClosed_bosonicSubmodule b).isComplete.completeSpace_coe
  let A := staticProbePathOperator b (.bounded v) hw hw₀ ht
  let M := boundedRealMultiplication g hLp
  let J : BosonicL2 b →ₗᵢ[ℂ] BosonicL2 b := LinearIsometry.id
  have hR (y : BosonicL2 b) : ∃ x, (J x).val = A y.val :=
    ⟨staticProbeBoundedHeat b v hw hw₀ ht y, rfl⟩
  have hE (i : I) : A (J (B i)).val = (Real.exp (-(T.val⁻¹ / 2) * E i) : ℂ) • (J (B i)).val := by
    exact congrArg (fun z : BosonicL2 b ↦ z.val) (hEigen i)
  rw [lintegral_staticProbeCut_eq_occupationTrace b (.bounded v) T hw hw₀ hg hg₀ hL hLp]
  rw [occupationTrace_cut_eq_weightedEigenTrace b T B J A M
    (isSelfAdjoint_staticProbePathOperator b (.bounded v) hw hw₀ ht)
    (isSelfAdjoint_boundedRealMultiplication g hLp) E hR (bosonic_boundedRealMultiplication b g hLp hSym) hE]
  apply tsum_congr
  intro i
  rw [norm_sq_boundedRealMultiplication_eq_integral]
  rfl


/-- Boltzmann weights computed from the physical tilted heat sum to its
closed-path partition function. -/
theorem staticProbeBoundedSpectralBoltzmann_hasSum
    (b : Box) (v : BoundedRepulsion) (T : Temperature) (hZ : 0 < interactionPartitionFunction b (.bounded v) T)
    {w : Torus b.side → ℝ} (hw : Measurable w) (hw₀ : ∀ x, 0 ≤ w x) {C : ℝ} (hwC : ∀ x, |w x| ≤ C)
    {I : Type} (B : HilbertBasis I ℂ (BosonicL2 b)) (E : I → ℝ)
    (hEigen : ∀ i, staticProbeBoundedHeat b v hw hw₀ (half_pos (inv_pos.mpr T.property)) (B i) =
      (Real.exp (-(T.val⁻¹ / 2) * E i) : ℂ) • B i) :
    HasSum (boltzmannWeight E T) (canonicalStaticFieldLoopMeasure b (.bounded v) T w (-1) univ).toReal := by
  let Z := canonicalStaticFieldLoopMeasure b (.bounded v) T w (-1) univ
  have hTest (i : I) : (∫ X, ‖(B i).val X‖ ^ 2) = 1 := by
    have h := OAI.IndicatorStrong.norm_sq_integral (f := (B i).val)
    change ‖B i‖ ^ 2 = _ at h
    rw [B.orthonormal.norm_eq_one i, one_pow] at h
    exact h.symm
  have hENN : Z = ∑' i, ENNReal.ofReal (boltzmannWeight E T i) := by
    have h := lintegral_staticProbeBoundedCut_eq_weightedSpectralTrace b v T hw hw₀
      (g := fun _ ↦ 1) measurable_const (fun _ ↦ zero_le_one) (fun _ ↦ le_rfl)
      (by simpa only [Complex.ofReal_one] using
        (memLp_top_const (μ := (volume : Measure (Configuration b))) (1 : ℂ))) (fun _ _ ↦ rfl) B E hEigen
    simpa only [hTest, one_pow, one_mul, ENNReal.ofReal_one, lintegral_const, mul_one] using h
  have hFin : (∑' i, ENNReal.ofReal (boltzmannWeight E T i)) ≠ ∞ := by
    rw [← hENN]
    exact (staticProbeLoopMass_pos_lt_top b (.bounded v) T hZ hw hwC).2.ne
  have hS := ENNReal.summable_toReal hFin
  have hS' : Summable (boltzmannWeight E T) := hS.congr
    (fun i ↦ ENNReal.toReal_ofReal (boltzmannWeight_pos E T i).le)
  have hReal := congrArg ENNReal.toReal hENN
  rw [ENNReal.tsum_toReal_eq (fun _ ↦ ENNReal.ofReal_ne_top)] at hReal
  simp only [ENNReal.toReal_ofReal (boltzmannWeight_pos E T _).le] at hReal
  rw [hReal]
  exact hS'.hasSum

private theorem staticProbeBoundedBoltzmann_hasSum_doubleTemperature
    (b : Box) (v : BoundedRepulsion) (T : Temperature)
    {w : Torus b.side → ℝ} (hw : Measurable w) (hw₀ : ∀ x, 0 ≤ w x) {C : ℝ} (hwC : ∀ x, |w x| ≤ C)
    {I : Type} (B : HilbertBasis I ℂ (BosonicL2 b)) (E : I → ℝ)
    (hEigen : ∀ i, staticProbeBoundedHeat b v hw hw₀ (half_pos (inv_pos.mpr T.property)) (B i) =
      (Real.exp (-(T.val⁻¹ / 2) * E i) : ℂ) • B i) :
    Summable (boltzmannWeight E (doubleTemperature T)) := by
  have hTime : (doubleTemperature T).val⁻¹ / 2 = T.val⁻¹ / 2 / 2 := by
    change (2 * T.val)⁻¹ / 2 = _
    field_simp [T.property.ne']
  have hEigen' (i : I) : staticProbeBoundedHeat b v hw hw₀ (half_pos (inv_pos.mpr (doubleTemperature T).property)) (B i) =
      (Real.exp (-((doubleTemperature T).val⁻¹ / 2) * E i) : ℂ) • B i := by
    let A (u : {u : ℝ // 0 < u}) := staticProbeBoundedHeat b v hw hw₀ u.property
    change A ⟨(doubleTemperature T).val⁻¹ / 2, half_pos (inv_pos.mpr (doubleTemperature T).property)⟩ (B i) = _
    rw [show (⟨(doubleTemperature T).val⁻¹ / 2, half_pos (inv_pos.mpr (doubleTemperature T).property)⟩ : {u : ℝ // 0 < u}) =
      ⟨T.val⁻¹ / 2 / 2, half_pos (half_pos (inv_pos.mpr T.property))⟩ from Subtype.ext hTime, hTime]
    exact staticProbeBoundedHeat_apply_half_of_apply b v hw hw₀ hwC (half_pos (inv_pos.mpr T.property)) (B i) (hEigen i)
  exact (staticProbeBoundedSpectralBoltzmann_hasSum b v (doubleTemperature T)
    (boundedPartitionFunction_pos b v _) hw hw₀ hwC B E hEigen').summable

/-- The normalized spectral Gibbs state of the actual bounded repulsive static
probe, with its unperturbed kinetic and pair energy. -/
def staticProbeBoundedPhysicalGibbsTrial (b : Box) (v : BoundedRepulsion) (T : Temperature)
    (hZ : 0 < interactionPartitionFunction b (.bounded v) T) {w : Torus b.side → ℝ}
    (hw : Measurable w) (hCont : ∀ᵐ x ∂volume, ContinuousAt w x) (hw₀ : ∀ x, 0 ≤ w x)
    {C : ℝ} (hwC : ∀ x, |w x| ≤ C) : SectorSpectralTrial b (.bounded v) := by
  let ht := half_pos (inv_pos.mpr T.property)
  let D := staticProbeBoundedSpectralResolution b v hw hCont hw₀ hwC ht
  let Z := (canonicalStaticFieldLoopMeasure b (.bounded v) T w (-1) univ).toReal
  have hP := staticProbeLoopMass_pos_lt_top b (.bounded v) T hZ hw hwC
  have hZpos : 0 < Z := ENNReal.toReal_pos hP.1.ne' hP.2.ne
  have hS := staticProbeBoundedSpectralBoltzmann_hasSum b v T hZ hw hw₀ hwC D.basis D.energy D.heat_eigen
  have hDouble := staticProbeBoundedBoltzmann_hasSum_doubleTemperature b v T hw hw₀ hwC D.basis D.energy D.heat_eigen
  let p (i : D.Index) := boltzmannWeight D.energy T i / Z
  have hP₀ (i : D.Index) : 0 ≤ p i := div_nonneg (boltzmannWeight_pos D.energy T i).le hZpos.le
  have hP₁ : HasSum p 1 := by
    have h := hS.div_const Z
    change HasSum p (Z / Z) at h
    rwa [div_self hZpos.ne'] at h
  have hO : Orthonormal ℂ (formEmbedding b (.bounded v) ∘ D.form) := by
    have hWave : formEmbedding b (.bounded v) ∘ D.form = D.basis := funext D.form_wave
    rw [hWave]
    exact D.basis.orthonormal
  refine ⟨D.Index, D.form, hO, p, hP₀, hP₁, ?_⟩
  have hET : Summable (fun i ↦ D.energy i * p i) := by
    have h := summable_gibbsEnergyMoment D.energy T D.energy_nonneg (by
      unfold partitionFunction
      rw [hS.tsum_eq]
      exact hZpos) hDouble
    unfold gibbsEnergyWeight partitionFunction at h
    rw [hS.tsum_eq] at h
    exact h
  simp_rw [mul_comm (p _)]
  refine hET.of_nonneg_of_le (fun i ↦ mul_nonneg (quadraticEnergy_nonneg b _ _) (hP₀ i)) (fun i ↦ ?_)
  apply mul_le_mul_of_nonneg_right _ (hP₀ i)
  rw [← D.energy_eq i]
  exact le_add_of_nonneg_right (integral_nonneg (fun X ↦ mul_nonneg
    (Finset.sum_nonneg (fun j _ ↦ hw₀ (X j))) (sq_nonneg _)))

set_option maxHeartbeats 1200000 in
/-- Every bounded nonnegative symmetric observation at the physical cut has
the same expectation in the normalized spectral Gibbs state. -/
theorem staticProbeBoundedPhysicalGibbsTrial_cut_hasSum (b : Box) (v : BoundedRepulsion) (T : Temperature)
    (hZ : 0 < interactionPartitionFunction b (.bounded v) T) {w : Torus b.side → ℝ}
    (hw : Measurable w) (hCont : ∀ᵐ x ∂volume, ContinuousAt w x) (hw₀ : ∀ x, 0 ≤ w x)
    {C : ℝ} (hwC : ∀ x, |w x| ≤ C) {f : Configuration b → ℝ} (hf : Measurable f) (hf₀ : ∀ X, 0 ≤ f X)
    {L : ℝ} (hL : ∀ X, f X ≤ L)
    (hSym : ∀ (σ : Equiv.Perm (Fin b.particles)) X, f (relabelConfiguration b σ X) = f X) :
    let U := staticProbeBoundedPhysicalGibbsTrial b v T hZ hw hCont hw₀ hwC
    HasSum (fun i ↦ U.weight i * ∫ X, f X * ‖(formEmbedding b (.bounded v) (U.state i)).val X‖ ^ 2)
      (∫ p, f p.2.1.1 ∂canonicalStaticFieldTiltedLaw b (.bounded v) T w (-1)) := by
  intro U
  let D := staticProbeBoundedSpectralResolution b v hw hCont hw₀ hwC (half_pos (inv_pos.mpr T.property))
  let Z := canonicalStaticFieldLoopMeasure b (.bounded v) T w (-1) univ
  let μ := canonicalStaticFieldLoopMeasure b (.bounded v) T w (-1)
  let ν := canonicalStaticFieldTiltedLaw b (.bounded v) T w (-1)
  let p := boltzmannWeight D.energy T
  let W (i : D.Index) := ∫ X, f X * ‖(D.basis i).val X‖ ^ 2
  have hZ₀ := staticProbeLoopMass_pos_lt_top b (.bounded v) T hZ hw hwC
  have hν : ν = Z⁻¹ • μ := canonicalStaticFieldTiltedLaw_eq_normalize b (.bounded v) T hw hwC hZ (-1)
  let g (X : Configuration b) := Real.sqrt (f X)
  have hg : Measurable g := Real.continuous_sqrt.measurable.comp hf
  have hg₀ (X : Configuration b) : 0 ≤ g X := Real.sqrt_nonneg _
  have hG (X : Configuration b) : g X ≤ Real.sqrt L := Real.sqrt_le_sqrt (hL X)
  have hLp : MemLp (fun X ↦ (g X : ℂ)) ∞ volume := by
    apply memLp_top_of_bound (Complex.continuous_ofReal.measurable.comp hg).aestronglyMeasurable (Real.sqrt L)
    exact Eventually.of_forall (fun X ↦ by
      change ‖(g X : ℂ)‖ ≤ _
      rw [Complex.norm_real, Real.norm_of_nonneg (hg₀ X)]
      exact hG X)
  have hTest (i : D.Index) : 0 ≤ W i := integral_nonneg (fun X ↦ mul_nonneg (hf₀ X) (sq_nonneg _))
  have hENN := lintegral_staticProbeBoundedCut_eq_weightedSpectralTrace b v T hw hw₀ hg hg₀ hG hLp
    (fun σ X ↦ congrArg Real.sqrt (hSym σ X)) D.basis D.energy D.heat_eigen
  have hW (X : Configuration b) : g X ^ 2 = f X := Real.sq_sqrt (hf₀ X)
  simp_rw [hW] at hENN
  have hμInt : Integrable (fun p : CanonicalLoopSample b ↦ f p.2.1.1) μ := by
    let _ : IsFiniteMeasure μ := ⟨hZ₀.2⟩
    refine Integrable.of_bound (hf.comp measurable_snd.fst.fst).aestronglyMeasurable L (Eventually.of_forall (fun p ↦ ?_))
    rw [Real.norm_of_nonneg (hf₀ p.2.1.1)]
    exact hL p.2.1.1
  have hμ : (∫⁻ p, ENNReal.ofReal (f p.2.1.1) ∂μ) = ENNReal.ofReal (∫ p, f p.2.1.1 ∂μ) :=
    (ofReal_integral_eq_lintegral_ofReal hμInt (Eventually.of_forall (fun p ↦ hf₀ p.2.1.1))).symm
  have hEq : ENNReal.ofReal (∫ p, f p.2.1.1 ∂μ) = ∑' i, ENNReal.ofReal (p i * W i) := hμ.symm.trans hENN
  have hSumm := ENNReal.summable_toReal (f := fun i ↦ ENNReal.ofReal (p i * W i))
    (by rw [← hEq]; exact ENNReal.ofReal_ne_top)
  have hNN (i : D.Index) : 0 ≤ p i * W i := mul_nonneg (boltzmannWeight_pos _ _ i).le (hTest i)
  have hReal := congrArg ENNReal.toReal hEq
  have hMeanNN : 0 ≤ ∫ p : CanonicalLoopSample b, f p.2.1.1 ∂μ :=
    integral_nonneg (fun p ↦ hf₀ p.2.1.1)
  rw [ENNReal.toReal_ofReal hMeanNN,
    ENNReal.tsum_toReal_eq (fun _ ↦ ENNReal.ofReal_ne_top)] at hReal
  simp only [ENNReal.toReal_ofReal (hNN _)] at hReal
  have hSum : HasSum (fun i ↦ p i * W i) (∫ p, f p.2.1.1 ∂μ) := by
    rw [hReal]
    exact (hSumm.congr (fun i ↦ ENNReal.toReal_ofReal (hNN i))).hasSum
  have hνInt : (∫ p, f p.2.1.1 ∂ν) = (∫ p, f p.2.1.1 ∂μ) / Z.toReal := by
    rw [hν, integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul, div_eq_inv_mul]
  rw [hνInt]
  refine (hSum.div_const Z.toReal).congr_fun (fun i ↦ ?_)
  have he : (formEmbedding b (.bounded v) (U.state i)).val = (D.basis i).val :=
    congrArg (fun x : BosonicL2 b ↦ x.val) (D.form_wave i)
  rw [he]
  change (p i / Z.toReal) * W i = (p i * W i) / Z.toReal
  ring

set_option maxHeartbeats 1200000 in
/-- The kinetic free energy of the actual tilted Gibbs state plus its exact
path occupation work equals the free energy of the tilted partition. -/
theorem staticProbeBoundedPhysicalGibbsTrial_exact_freeEnergy
    (b : Box) (v : BoundedRepulsion) (T : Temperature)
    (hZ : 0 < interactionPartitionFunction b (.bounded v) T) {w : Torus b.side → ℝ}
    (hw : Measurable w) (hCont : ∀ᵐ x ∂volume, ContinuousAt w x) (hw₀ : ∀ x, 0 ≤ w x)
    {C : ℝ} (hwC : ∀ x, |w x| ≤ C) :
    let U := staticProbeBoundedPhysicalGibbsTrial b v T hZ hw hCont hw₀ hwC
    U.energy - T.val * U.entropy + canonicalStaticFieldTiltedOccupation b (.bounded v) T w (-1) =
      -T.val * Real.log (canonicalStaticFieldLoopMeasure b (.bounded v) T w (-1) univ).toReal := by
  intro U
  let D := staticProbeBoundedSpectralResolution b v hw hCont hw₀ hwC (half_pos (inv_pos.mpr T.property))
  let Z := (canonicalStaticFieldLoopMeasure b (.bounded v) T w (-1) univ).toReal
  let O := canonicalStaticFieldTiltedOccupation b (.bounded v) T w (-1)
  let Q (i : U.Index) := quadraticEnergy b (.bounded v) (hilbertJetEquiv b (U.state i).val)
  let W (i : U.Index) := ∫ X, cutFieldSum b w X * ‖(formEmbedding b (.bounded v) (U.state i)).val X‖ ^ 2
  have hP := staticProbeLoopMass_pos_lt_top b (.bounded v) T hZ hw hwC
  have hZpos : 0 < Z := ENNReal.toReal_pos hP.1.ne' hP.2.ne
  have hN (X : Configuration b) : 0 ≤ cutFieldSum b w X := Finset.sum_nonneg (fun i _ ↦ hw₀ (X i))
  have hB (X : Configuration b) : cutFieldSum b w X ≤ (b.particles : ℝ) * C := by
    unfold cutFieldSum
    calc
      _ ≤ ∑ _i : Fin b.particles, C := Finset.sum_le_sum (fun i _ ↦ (le_abs_self _).trans (hwC (X i)))
      _ = _ := by simp
  have hMoment : HasSum (fun i ↦ U.weight i * W i) O := by
    dsimp only [O]
    rw [canonicalStaticFieldTiltedOccupation_eq_cut b (.bounded v) T hw hwC hZ]
    exact staticProbeBoundedPhysicalGibbsTrial_cut_hasSum b v T hZ hw hCont hw₀ hwC (measurable_cutFieldSum b hw)
      hN hB (cutFieldSum_relabel b w)
  have hEnergy : HasSum (fun i ↦ U.weight i * D.energy i) (U.energy + O) := by
    refine (U.energy_summable.hasSum.add hMoment).congr_fun (fun i ↦ ?_)
    change U.weight i * D.energy i = U.weight i * Q i + U.weight i * W i
    have hQ : Q i + W i = D.energy i := by
      have h := D.energy_eq i
      have he : (formEmbedding b (.bounded v) (U.state i)).val = (D.basis i).val :=
        congrArg (fun x : BosonicL2 b ↦ x.val) (D.form_wave i)
      change quadraticEnergy b (.bounded v) (hilbertJetEquiv b (D.form i).val) +
        ∫ X, cutFieldSum b w X * ‖(formEmbedding b (.bounded v) (U.state i)).val X‖ ^ 2 = _
      simp only [he]
      exact h
    rw [← hQ, mul_add]
  have hTerm (i : U.Index) : T.val * Real.negMulLog (U.weight i) =
      U.weight i * D.energy i + (T.val * Real.log Z) * U.weight i := by
    change D.Index at i
    let p := U.weight i
    have hp : p = boltzmannWeight D.energy T i / Z := rfl
    have hLog : Real.log p = -D.energy i / T.val - Real.log Z := by
      rw [hp, Real.log_div (boltzmannWeight_pos _ _ _).ne' hZpos.ne', boltzmannWeight, Real.log_exp]
    change T.val * Real.negMulLog p = p * D.energy i + (T.val * Real.log Z) * p
    rw [Real.negMulLog, hLog]
    field_simp [T.property.ne']
    ring
  have hSum := hEnergy.add (U.weight_sum.mul_left (T.val * Real.log Z))
  have hEnt := (hSum.congr_fun (fun i ↦ hTerm i)).tsum_eq
  rw [tsum_mul_left, mul_one] at hEnt
  change T.val * U.entropy = U.energy + O + T.val * Real.log Z at hEnt
  change U.energy - T.val * U.entropy + O = -T.val * Real.log Z
  linarith only [hEnt]


end
end BoseEinstein

