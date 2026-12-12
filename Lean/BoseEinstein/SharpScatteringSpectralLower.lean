import BoseEinstein.LocalNumberTailFreeEnergy
import BoseEinstein.SharpScatteringFormClosure

/-!
# Spectral averaging of the local sharp scattering bound

The pointwise bound controls the nonnegative observable by summable kinetic,
interaction, and derivative-moment terms. This also gives summability across
particle sectors, even if the norms of the sector operators are unbounded.
-/

namespace BoseEinstein

open MeasureTheory
open scoped InnerProductSpace

noncomputable section

/-- The measured version of the pure-wave Sobolev error in one particle sector. -/
def SectorSpectralTrial.sharpScatteringMoment {b : Box} {v : Interaction}
    (s : SectorSpectralTrial b v) (P l : ℝ) (j : ℕ) : ℝ :=
  s.modeExpectation (lowMomentumMoment b.side P j) +
    l ^ 2 * s.modeExpectation (lowMomentumMoment b.side P (j + 1)) +
    l ^ 4 * s.modeExpectation (lowMomentumMoment b.side P (j + 2))

/-- The spectral expectation of the quadratic form of a sector operator. -/
def SectorSpectralTrial.sharpScatteringObservableMean {b : Box} {v : Interaction}
    (s : SectorSpectralTrial b v) (A : ConfigurationL2 b →L[ℂ] ConfigurationL2 b) : ℝ :=
  ∑' i, s.weight i *
    (⟪(formEmbedding b v (s.state i)).val, A (formEmbedding b v (s.state i)).val⟫_ℂ).re

/-- The expectation of the sector observables in a number-diagonal Fock trial. -/
def FockSpectralTrial.sharpScatteringObservableMean {L : SideLength} {v : Interaction}
    (s : FockSpectralTrial L v)
    (A : ∀ n, ConfigurationL2 ⟨n, L⟩ →L[ℂ] ConfigurationL2 ⟨n, L⟩) : ℝ :=
  ∑' n, s.weightedSectorObservable (fun n t ↦ t.sharpScatteringObservableMean (A n)) n

/-- The pure-wave estimate to be averaged, with the rescaled high-mode
kinetic energy, the physical pair integral, and both Sobolev errors. -/
def SharpScatteringFormBound {b : Box} (v : Interaction)
    (A : ConfigurationL2 b →L[ℂ] ConfigurationL2 b) (P l ε S q r₀ a G₀ H₀ : ℝ) : Prop :=
  ∀ w : hilbertFormDomain b v,
    let ψ := (formEmbedding b v w).val
    ‖ψ‖ = 1 →
    (1 - ε) ^ 2 * a * (⟪ψ, A ψ⟫_ℂ).re -
      sharpScatteringReplacementError ε S q r₀ a l
        (G₀ * configurationScatteringWeightedMoment b ψ P l 0)
        (H₀ * configurationScatteringWeightedMoment b ψ P l 1) ≤
      (1 - ε) * configurationOccupationExpectation b ψ (highMomentumKinetic b.side P) +
        rescaledKineticCoefficient * (∫ X, v.pairEnergy b X * ‖ψ X‖ ^ 2)

/-- Finite Fourier estimates for a bounded interaction give the physical
form inequality with the energy convention of the spectral trial. -/
theorem SharpScatteringFormBound.of_polynomial {b : Box} (v : BoundedRepulsion)
    (A : ConfigurationL2 b →L[ℂ] ConfigurationL2 b) {P l ε S₀ q a G₀ H₀ : ℝ} (hP : 0 ≤ P)
    (hPoly : ∀ (S : Finset (ModeAssignment b.particles)) (c : ModeAssignment b.particles → ℂ),
      let ψ : ConfigurationL2 b := ∑ k ∈ S, c k • configurationFourierBasis b k
      (1 - ε) ^ 2 * a * (⟪ψ, A ψ⟫_ℂ).re -
        sharpScatteringReplacementError ε S₀ q v.range a l
          (G₀ * finiteFourierScatteringWeightedMoment b S c P l 0)
          (H₀ * finiteFourierScatteringWeightedMoment b S c P l 1) ≤
        (1 - ε) * finiteFourierOccupationExpectation b S c (highMomentumKinetic b.side P) +
          rescaledKineticCoefficient *
            (∫ X, (Interaction.bounded v).pairEnergy b X * ‖configurationFourierPolynomial b S c X‖ ^ 2)) :
    SharpScatteringFormBound (.bounded v) A P l ε S₀ q v.range a G₀ H₀ := by
  intro w
  dsimp only
  intro _
  have hw := hasFourierGradient_of_mem_formDomain b (.bounded v)
    ((mem_hilbertFormDomain b (.bounded v) w.val).1 w.property)
  simpa only [formEmbedding_val] using sharpScattering_formDomain_of_polynomial b v A hP
    ε S₀ q a l G₀ H₀ rescaledKineticCoefficient hPoly _ hw

private theorem sharpScattering_high_bounds (L : SideLength) (P : ℝ) (k : Mode) :
    0 ≤ highMomentumKinetic L P k ∧ highMomentumKinetic L P k ≤
      rescaledKineticCoefficient * momentumNorm L k ^ 2 := by
  have h := mul_nonneg rescaledKineticCoefficient_pos.le (sq_nonneg (momentumNorm L k))
  unfold highMomentumKinetic
  split
  · exact ⟨h, le_rfl⟩
  · exact ⟨le_rfl, h⟩

private theorem sharpScattering_low_bound (L : SideLength) {P : ℝ} (hP : 0 ≤ P)
    (j : ℕ) (k : Mode) :
    lowMomentumMoment L P j k ≤ P ^ (2 * j) * momentumNorm L k ^ 2 := by
  unfold lowMomentumMoment
  split
  · next hk =>
    rw [pow_add, mul_comm (P ^ (2 * j))]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (show 0 ≤ momentumNorm L k from Real.sqrt_nonneg _) hk _) (sq_nonneg _)
  · exact mul_nonneg (pow_nonneg hP _) (sq_nonneg _)

private theorem hasSum_sharpScatteringReplacementError {ι : Type*} {G H : ι → ℝ} {g h : ℝ}
    (hG : HasSum G g) (hH : HasSum H h) (ε S q r₀ a l : ℝ) :
    HasSum (fun i ↦ sharpScatteringReplacementError ε S q r₀ a l (G i) (H i))
      (sharpScatteringReplacementError ε S q r₀ a l g h) :=
  (((hG.mul_left (S / l ^ 3)).mul_left (q * r₀ ^ 2)).add
    ((hH.mul_left (S / l ^ 3)).mul_left ((1 - ε) * a * l ^ 4))).mul_left ((1 - ε) / ε)

private theorem summable_observable_of_mul_le {ι : Type*} {F R : ι → ℝ} {a r : ℝ}
    (ha : 0 < a) (hF : ∀ i, 0 ≤ F i) (hR : HasSum R r) (h : ∀ i, a * F i ≤ R i) :
    Summable F ∧ a * (∑' i, F i) ≤ r := by
  have hS := (hR.summable.mul_left a⁻¹).of_nonneg_of_le hF (fun i ↦ by
    rw [← div_eq_inv_mul]
    exact (le_div_iff₀ ha).2 (by rw [mul_comm]; exact h i))
  have hLe := (hS.mul_left a).tsum_le_tsum h hR.summable
  rw [tsum_mul_left, hR.tsum_eq] at hLe
  exact ⟨hS, hLe⟩

private theorem SectorSpectralTrial.sharpScatteringMoment_hasSum {b : Box} {v : Interaction}
    (s : SectorSpectralTrial b v) {P : ℝ} (hP : 0 ≤ P) (l : ℝ) (j : ℕ) :
    HasSum (fun i ↦ s.weight i *
      configurationScatteringWeightedMoment b (formEmbedding b v (s.state i)).val P l j)
      (s.sharpScatteringMoment P l j) := by
  have hLow (k : ℕ) := (s.modeExpectation_hasSum (pow_nonneg hP (2 * k))
    (lowMomentumMoment_nonneg b.side P k) (sharpScattering_low_bound b.side hP k)).1
  refine (((hLow j).add ((hLow (j + 1)).mul_left (l ^ 2))).add
    ((hLow (j + 2)).mul_left (l ^ 4))).congr_fun (fun i ↦ ?_)
  simp only [configurationScatteringWeightedMoment, formEmbedding_val]
  ring

private theorem FockSpectralTrial.sharpScatteringMoment_hasSum {L : SideLength} {v : Interaction}
    (s : FockSpectralTrial L v) (hE : Summable s.weightedSectorEnergy)
    {u : ℝ} (hP : 0 ≤ -Real.log u) (l : ℝ) (j : ℕ) :
    HasSum (s.weightedSectorObservable (fun _ t ↦ t.sharpScatteringMoment (-Real.log u) l j))
      (sharpScatteringWeightedMoment s u l j) := by
  have hLow (k : ℕ) := s.modeExpectation_hasSum_sectors hE (pow_nonneg hP (2 * k))
    (lowMomentumMoment_nonneg L (-Real.log u) k) (sharpScattering_low_bound L hP k)
  refine (((hLow j).add ((hLow (j + 1)).mul_left (l ^ 2))).add
    ((hLow (j + 2)).mul_left (l ^ 4))).congr_fun (fun n ↦ ?_)
  by_cases hn : 0 < s.numberWeight n
  · simp only [FockSpectralTrial.weightedSectorObservable, dite_eq_left hn,
      SectorSpectralTrial.sharpScatteringMoment]
    ring
  · simp [FockSpectralTrial.weightedSectorObservable, hn]

set_option maxHeartbeats 1000000 in
/-- The sharp form estimate passes to a spectral trial in a fixed sector. -/
theorem SectorSpectralTrial.sharpScatteringLower {b : Box} {v : Interaction}
    (s : SectorSpectralTrial b v) (A : ConfigurationL2 b →L[ℂ] ConfigurationL2 b)
    {P l ε S q r₀ a G₀ H₀ : ℝ} (hP : 0 ≤ P) (hε : ε < 1) (ha : 0 < a)
    (hA : ∀ ψ, 0 ≤ (⟪ψ, A ψ⟫_ℂ).re) (hForm : SharpScatteringFormBound v A P l ε S q r₀ a G₀ H₀) :
    0 ≤ s.sharpScatteringObservableMean A ∧
    (1 - ε) ^ 2 * a * s.sharpScatteringObservableMean A -
      sharpScatteringReplacementError ε S q r₀ a l
        (G₀ * s.sharpScatteringMoment P l 0) (H₀ * s.sharpScatteringMoment P l 1) ≤
      (1 - ε) * s.modeExpectation (highMomentumKinetic b.side P) +
        rescaledKineticCoefficient * s.pairEnergyMean := by
  have hHigh := (s.modeExpectation_hasSum rescaledKineticCoefficient_pos.le
    (fun k ↦ (sharpScattering_high_bounds b.side P k).1)
    (fun k ↦ (sharpScattering_high_bounds b.side P k).2)).1
  have hPair := s.pairEnergyMean_hasSum.1
  have hError := hasSum_sharpScatteringReplacementError
    ((s.sharpScatteringMoment_hasSum hP l 0).mul_left G₀)
    ((s.sharpScatteringMoment_hasSum hP l 1).mul_left H₀) ε S q r₀ a l
  have hControl := ((hHigh.mul_left (1 - ε)).add (hPair.mul_left rescaledKineticCoefficient)).add hError
  let ψ (i : s.Index) := (formEmbedding b v (s.state i)).val
  let F (i : s.Index) := s.weight i * (⟪ψ i, A (ψ i)⟫_ℂ).re
  have hF (i : s.Index) : 0 ≤ F i := mul_nonneg (s.weight_nonneg i) (hA (ψ i))
  obtain ⟨_, h⟩ := summable_observable_of_mul_le
    (mul_pos (pow_pos (sub_pos.mpr hε) 2) ha) hF hControl (fun i ↦ by
      have hNorm : ‖ψ i‖ = 1 := s.orthonormal_state.norm_eq_one i
      have hPure := hForm (s.state i) hNorm
      change (1 - ε) ^ 2 * a * (⟪ψ i, A (ψ i)⟫_ℂ).re -
        sharpScatteringReplacementError ε S q r₀ a l
          (G₀ * configurationScatteringWeightedMoment b (ψ i) P l 0)
          (H₀ * configurationScatteringWeightedMoment b (ψ i) P l 1) ≤
        (1 - ε) * configurationOccupationExpectation b (ψ i) (highMomentumKinetic b.side P) +
          rescaledKineticCoefficient * (∫ X, v.pairEnergy b X * ‖ψ i X‖ ^ 2) at hPure
      convert mul_le_mul_of_nonneg_left (sub_le_iff_le_add.mp hPure) (s.weight_nonneg i) using 1
      · dsimp only [F]
        ring
      · simp only [sharpScatteringReplacementError, ψ, formEmbedding_val]
        ring)
  exact ⟨tsum_nonneg hF, sub_le_iff_le_add.mpr h⟩

set_option maxHeartbeats 1000000 in
/-- At the logarithmic cutoff, a sharp pure-form inequality yields the
summed local estimate used by the free-energy error absorption theorem. -/
theorem FockSpectralTrial.sharpScatteringLower {L : SideLength} {v : Interaction}
    (s : FockSpectralTrial L v) (hE : Summable s.weightedSectorEnergy)
    (A : ∀ n, ConfigurationL2 ⟨n, L⟩ →L[ℂ] ConfigurationL2 ⟨n, L⟩)
    {u l ε S q r₀ a G₀ H₀ : ℝ} (hP : 0 ≤ -Real.log u) (hε : ε < 1) (ha : 0 < a)
    (hA : ∀ n ψ, 0 ≤ (⟪ψ, A n ψ⟫_ℂ).re)
    (hForm : ∀ n, SharpScatteringFormBound v (A n) (-Real.log u) l ε S q r₀ a G₀ H₀) :
    HasSum (s.weightedSectorObservable (fun n t ↦ t.sharpScatteringObservableMean (A n)))
      (s.sharpScatteringObservableMean A) ∧
    (1 - ε) ^ 2 * a * s.sharpScatteringObservableMean A -
      sharpScatteringReplacementError ε S q r₀ a l
        (G₀ * sharpScatteringWeightedMoment s u l 0) (H₀ * sharpScatteringWeightedMoment s u l 1) ≤
      (1 - ε) * s.modeExpectation (highMomentumKinetic L (-Real.log u)) +
        s.rescaledEnergyAboveKinetic := by
  have hHigh := s.modeExpectation_hasSum_sectors hE rescaledKineticCoefficient_pos.le
    (fun k ↦ (sharpScattering_high_bounds L (-Real.log u) k).1)
    (fun k ↦ (sharpScattering_high_bounds L (-Real.log u) k).2)
  have hPair := s.pairEnergyMean_hasSum hE
  have hError := hasSum_sharpScatteringReplacementError
    ((s.sharpScatteringMoment_hasSum hE hP l 0).mul_left G₀)
    ((s.sharpScatteringMoment_hasSum hE hP l 1).mul_left H₀) ε S q r₀ a l
  have hControl := ((hHigh.mul_left (1 - ε)).add (hPair.mul_left rescaledKineticCoefficient)).add hError
  have hSector (n : ℕ) (hn : 0 < s.numberWeight n) :=
    (s.sector n hn).sharpScatteringLower (A n) hP hε ha (hA n) (hForm n)
  let F := s.weightedSectorObservable (fun n t ↦ t.sharpScatteringObservableMean (A n))
  have hF (n : ℕ) : 0 ≤ F n := s.weightedSectorObservable_nonneg (fun n hn ↦ (hSector n hn).1) n
  obtain ⟨hS, h⟩ := summable_observable_of_mul_le
    (mul_pos (pow_pos (sub_pos.mpr hε) 2) ha) hF hControl (fun n ↦ by
      by_cases hn : 0 < s.numberWeight n
      · convert mul_le_mul_of_nonneg_left (sub_le_iff_le_add.mp (hSector n hn).2) hn.le using 1
        · simp only [F, FockSpectralTrial.weightedSectorObservable, dite_eq_left hn]
          ring
        · simp only [FockSpectralTrial.weightedSectorObservable, dite_eq_left hn, sharpScatteringReplacementError]
          ring
      · simp [F, FockSpectralTrial.weightedSectorObservable, hn, sharpScatteringReplacementError])
  rw [s.rescaledEnergyAboveKinetic_eq_pairEnergyMean hE]
  exact ⟨hS.hasSum, sub_le_iff_le_add.mpr h⟩

private theorem sharpScatteringWeightedMoment_nonneg {L : SideLength} {v : Interaction}
    (s : FockSpectralTrial L v) (u l : ℝ) (j : ℕ) : 0 ≤ sharpScatteringWeightedMoment s u l j := by
  have h (k : ℕ) : 0 ≤ s.modeExpectation (lowMomentumMoment L (-Real.log u) k) :=
    tsum_nonneg (fun n ↦ mul_nonneg (s.modeProbability_nonneg n)
      (occupationGapEnergy_nonneg (lowMomentumMoment_nonneg L (-Real.log u) k) n.2.counts))
  exact add_nonneg (add_nonneg (h j) (mul_nonneg (sq_nonneg _) (h _)))
    (mul_nonneg (by positivity) (h _))

private theorem sharpScatteringReplacementError_le_of_multipliers {ε S q r₀ a l G H G₀ H₀ M : ℝ}
    (hε : ε ∈ Set.Ioo (0 : ℝ) 1) (hS : 0 ≤ S) (hq : 0 ≤ q) (ha : 0 ≤ a) (hl : 0 < l)
    (hG : 0 ≤ G) (hH : 0 ≤ H) (hG₀ : G₀ ≤ M) (hH₀ : H₀ ≤ M) :
    sharpScatteringReplacementError ε S q r₀ a l (G₀ * G) (H₀ * H) ≤
      sharpScatteringReplacementError ε (S * M) q r₀ a l G H := by
  have hS' : 0 ≤ S / l ^ 3 := by positivity
  have hε' : 0 ≤ 1 - ε := sub_nonneg.mpr hε.2.le
  have hG' : S / l ^ 3 * (G₀ * G) ≤ (S * M) / l ^ 3 * G := by
    calc
      _ ≤ S / l ^ 3 * (M * G) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hG₀ hG) hS'
      _ = _ := by ring
  have hH' : S / l ^ 3 * (H₀ * H) ≤ (S * M) / l ^ 3 * H := by
    calc
      _ ≤ S / l ^ 3 * (M * H) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hH₀ hH) hS'
      _ = _ := by ring
  exact mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_left hG' (mul_nonneg hq (sq_nonneg _)))
      (mul_le_mul_of_nonneg_left hH' (by positivity))) (div_nonneg hε' hε.1.le)

set_option maxHeartbeats 1000000 in
/-- The physical form inequality gives the normalized dilute lower bound
after countable spectral averaging and the ideal-reference error estimates. -/
theorem exists_sharpScattering_spectralFreeEnergy_lower {β₀ D F ε S Q R A G₀ H₀ : ℝ}
    (hβ₀ : 0 < β₀) (hD : 0 ≤ D) (hF : 0 ≤ F) (hε : ε ∈ Set.Ioo (0 : ℝ) 1)
    (hS : 0 ≤ S) (hQ : 0 ≤ Q) (hR : 0 ≤ R) (hA : 0 ≤ A) :
    ∃ C > (0 : ℝ), ∃ u₀ > (0 : ℝ), ∀ (L : SideLength) (v : Interaction)
      (s : FockSpectralTrial L v)
      (B : ∀ n, ConfigurationL2 ⟨n, L⟩ →L[ℂ] ConfigurationL2 ⟨n, L⟩)
      {u β l q r₀ a : ℝ} (hβ : β₀ ≤ β),
      1 ≤ L.val → 0 < u → u ≤ u₀ → u ≤ l → l ≤ 1 → u ^ (-(1 / 2 : ℝ)) ≤ L.val →
      Summable s.weightedSectorEnergy → s.meanParticles / L.val ^ 3 ≤ D →
      s.rescaledFreeEnergy (hβ₀.trans_le hβ) / L.val ^ 3 + idealContinuumLogPressure β / β ≤ F * u →
      0 ≤ q → q ≤ Q * u → 0 ≤ r₀ → r₀ ≤ R * u → 0 < a → a ≤ A * u →
      (∀ n ψ, 0 ≤ (⟪ψ, B n ψ⟫_ℂ).re) →
      (∀ n, SharpScatteringFormBound v (B n) (-Real.log u) l ε S q r₀ a G₀ H₀) →
      (1 - ε) ^ 2 * (a / u) * (s.sharpScatteringObservableMean B / L.val ^ 3) -
        C * (l + u ^ 2 / l ^ 3 + u ^ (3 / 16 : ℝ)) ≤
        (s.rescaledFreeEnergy (hβ₀.trans_le hβ) / L.val ^ 3 + idealContinuumLogPressure β / β) / u := by
  let M := max 0 (max G₀ H₀)
  have hM : 0 ≤ M := le_max_left _ _
  obtain ⟨C, hC, u₀, hu₀, hLower⟩ := exists_sharpScattering_rescaledFreeEnergy_lower
    hβ₀ hD hF hε (mul_nonneg hS hM) hQ hR hA
  refine ⟨C, hC, u₀, hu₀, ?_⟩
  intro L v s B u β l q r₀ a hβ hL hu hU hul hl₁ hSize hE hN hFree hq₀ hq hr₀₀ hr₀ ha₀ ha hB hForm
  have hP : 0 ≤ -Real.log u := neg_nonneg.mpr (Real.log_nonpos hu.le (hul.trans hl₁))
  have hLocal := (s.sharpScatteringLower hE B hP hε.2 ha₀ hB hForm).2
  have hError := sharpScatteringReplacementError_le_of_multipliers (r₀ := r₀) hε hS hq₀ ha₀.le (hu.trans_le hul)
    (sharpScatteringWeightedMoment_nonneg s u l 0) (sharpScatteringWeightedMoment_nonneg s u l 1)
    (show G₀ ≤ M from (le_max_left _ _).trans (le_max_right _ _))
    (show H₀ ≤ M from (le_max_right _ _).trans (le_max_right _ _))
  exact hLower L v s hβ hL hu hU hul hl₁ hSize hE hN hFree hq₀ hq hr₀₀ hr₀ ha₀.le ha le_rfl le_rfl
    ((sub_le_sub_left hError _).trans hLocal)

end
end BoseEinstein
