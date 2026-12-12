import BoseEinstein.FourierOccupationLimit

/-!
# Additive momentum observables in spectral trials
-/

namespace BoseEinstein

open MeasureTheory

noncomputable section

/-- Group a form-domain Fourier expectation by the occupations of the bosonic basis. -/
theorem formEmbedding_occupationExpectation_hasSum (b : Box) (v : Interaction)
    (w : hilbertFormDomain b v) {g : Mode → ℝ} {D : ℝ} (hg : ∀ k, 0 ≤ g k)
    (hD : ∀ k, g k ≤ D * momentumNorm b.side k ^ 2) :
    HasSum (fun k ↦ occupationGapEnergy g k.counts * ‖(occupationBasis b).repr (formEmbedding b v w) k‖ ^ 2)
      (configurationOccupationExpectation b (hilbertJetEquiv b w.val).1 g) := by
  have hw := hasFourierGradient_of_mem_formDomain b v ((mem_hilbertFormDomain b v w.val).1 w.property)
  apply hasSum_weightedOccupation b (formEmbedding b v w)
  have h := (configurationOccupationExpectation_summable b (hilbertJetEquiv b w.val) hw g hg D hD).hasSum
  refine h.congr_fun (fun k ↦ ?_)
  rw [formEmbedding_val, mul_comm]

/-- Measured expectation of an additive momentum observable in a fixed sector. -/
def SectorSpectralTrial.modeExpectation {b : Box} {v : Interaction}
    (s : SectorSpectralTrial b v) (g : Mode → ℝ) : ℝ :=
  ∑' k, s.modeProbability k * occupationGapEnergy g k.counts

/-- Under a kinetic majorant, the spectral average is summable and equals the
expectation measured in the occupation basis. -/
theorem SectorSpectralTrial.modeExpectation_hasSum {b : Box} {v : Interaction}
    (s : SectorSpectralTrial b v) {g : Mode → ℝ} {D : ℝ} (hD₀ : 0 ≤ D)
    (hg : ∀ k, 0 ≤ g k) (hD : ∀ k, g k ≤ D * momentumNorm b.side k ^ 2) :
    HasSum (fun i ↦ s.weight i * configurationOccupationExpectation b (hilbertJetEquiv b (s.state i).val).1 g)
      (s.modeExpectation g) ∧
      HasSum (fun k ↦ s.modeProbability k * occupationGapEnergy g k.counts) (s.modeExpectation g) ∧
      0 ≤ s.modeExpectation g ∧ s.modeExpectation g ≤ D * s.energy := by
  let f (k : Occupation b.particles) := occupationGapEnergy g k.counts
  let e (i : s.Index) := configurationOccupationExpectation b (hilbertJetEquiv b (s.state i).val).1 g
  have hf (k) : 0 ≤ f k := occupationGapEnergy_nonneg hg k.counts
  have hRow (i) : HasSum (fun k ↦ f k * ‖(occupationBasis b).repr (formEmbedding b v (s.state i)) k‖ ^ 2) (e i) :=
    formEmbedding_occupationExpectation_hasSum b v (s.state i) hg hD
  have he₀ (i) : 0 ≤ e i := by
    rw [← (hRow i).tsum_eq]
    exact tsum_nonneg (fun k ↦ mul_nonneg (hf k) (sq_nonneg _))
  have he (i) : e i ≤ D * quadraticEnergy b v (hilbertJetEquiv b (s.state i).val) := by
    have hK := (formEmbedding_kinetic_hasSum b v (s.state i)).mul_left D
    have hK' := (hK.congr_fun (fun k ↦
      mul_assoc D (occupationKineticEnergy b.side k) _))
    calc
      e i = ∑' k, f k * ‖(occupationBasis b).repr (formEmbedding b v (s.state i)) k‖ ^ 2 :=
        (hRow i).tsum_eq.symm
      _ ≤ ∑' k, (D * occupationKineticEnergy b.side k) *
          ‖(occupationBasis b).repr (formEmbedding b v (s.state i)) k‖ ^ 2 := by
        refine (hRow i).summable.tsum_le_tsum (fun k ↦ ?_) hK'.summable
        apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
        simpa only [zero_mul, add_zero] using
          occupationGapEnergy_le_affine_kinetic b.side k (A := D) (B := 0)
            (fun j ↦ (hD j).trans_eq (add_zero _).symm)
      _ = D * ∑ p : Direction b, ‖(hilbertJetEquiv b (s.state i).val).2 p‖ ^ 2 := hK'.tsum_eq
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right
        (integral_nonneg (fun X ↦ mul_nonneg (v.pairEnergy_nonneg b X) (sq_nonneg _)))) hD₀
  have hBound := (s.energy_summable.mul_left D).congr (fun i ↦
    mul_left_comm D (s.weight i) _)
  have hle (i) := mul_le_mul_of_nonneg_left (he i) (s.weight_nonneg i)
  have hS := hBound.of_nonneg_of_le (fun i ↦ mul_nonneg (s.weight_nonneg i) (he₀ i)) hle
  have h := hasSum_spectralBasisWeights_observable (occupationBasis b) (formEmbedding b v ∘ s.state)
    s.orthonormal_state.norm_eq_one s.weight s.weight_nonneg s.weight_sum f hf hRow hS.hasSum
  change HasSum (fun k ↦ s.modeProbability k * f k) _ at h
  have hEq : s.modeExpectation g = ∑' i, s.weight i * e i := h.tsum_eq
  rw [hEq]
  refine ⟨hS.hasSum, h, tsum_nonneg (fun i ↦ mul_nonneg (s.weight_nonneg i) (he₀ i)), ?_⟩
  calc
    _ ≤ ∑' i, s.weight i * (D * quadraticEnergy b v (hilbertJetEquiv b (s.state i).val)) :=
      hS.tsum_le_tsum hle hBound
    _ = ∑' i, D * (s.weight i * quadraticEnergy b v (hilbertJetEquiv b (s.state i).val)) :=
      tsum_congr (fun i ↦ mul_left_comm (s.weight i) D _)
    _ = D * s.energy := by rw [tsum_mul_left, SectorSpectralTrial.energy]

/-- A spectral sector observable weighted by the sector probability, with zero
contribution from sectors of zero probability. -/
def FockSpectralTrial.weightedSectorObservable {L : SideLength} {v : Interaction}
    (s : FockSpectralTrial L v) (F : ∀ n, SectorSpectralTrial ⟨n, L⟩ v → ℝ) (n : ℕ) : ℝ :=
  if hn : 0 < s.numberWeight n then s.numberWeight n * F n (s.sector n hn) else 0

theorem FockSpectralTrial.weightedSectorObservable_nonneg {L : SideLength} {v : Interaction}
    (s : FockSpectralTrial L v) {F : ∀ n, SectorSpectralTrial ⟨n, L⟩ v → ℝ}
    (hF : ∀ n hn, 0 ≤ F n (s.sector n hn)) (n : ℕ) :
    0 ≤ s.weightedSectorObservable F n := by
  unfold FockSpectralTrial.weightedSectorObservable
  split
  · exact mul_nonneg (s.numberWeight_nonneg n) (hF n _)
  · exact le_rfl

theorem FockSpectralTrial.weightedSectorObservable_summable_of_le {L : SideLength} {v : Interaction}
    (s : FockSpectralTrial L v) {F : ∀ n, SectorSpectralTrial ⟨n, L⟩ v → ℝ} {c : ℕ → ℝ}
    (hc : Summable c) (hc₀ : ∀ n, 0 ≤ c n)
    (hF : ∀ n hn, 0 ≤ F n (s.sector n hn))
    (hFc : ∀ n hn, s.numberWeight n * F n (s.sector n hn) ≤ c n) :
    Summable (s.weightedSectorObservable F) := by
  refine hc.of_nonneg_of_le (s.weightedSectorObservable_nonneg hF) (fun n ↦ ?_)
  unfold FockSpectralTrial.weightedSectorObservable
  split
  · exact hFc n _
  · exact hc₀ n

theorem FockSpectralTrial.weightedSectorEnergy_nonneg {L : SideLength} {v : Interaction}
    (s : FockSpectralTrial L v) (n : ℕ) : 0 ≤ s.weightedSectorEnergy n :=
  s.weightedSectorObservable_nonneg
    (F := fun _ t ↦ t.energy)
    (fun n hn ↦ tsum_nonneg (fun i ↦ mul_nonneg ((s.sector n hn).weight_nonneg i) (quadraticEnergy_nonneg _ _ _))) n

/-- The occupation measurement and the sector average give the same Fock
expectation for any nonnegative dispersion bounded by kinetic energy. -/
theorem FockSpectralTrial.modeExpectation_hasSum_sectors {L : SideLength} {v : Interaction}
    (s : FockSpectralTrial L v) (hE : Summable s.weightedSectorEnergy)
    {g : Mode → ℝ} {D : ℝ} (hD₀ : 0 ≤ D) (hg : ∀ k, 0 ≤ g k)
    (hD : ∀ k, g k ≤ D * momentumNorm L k ^ 2) :
    HasSum (s.weightedSectorObservable (fun _ t ↦ t.modeExpectation g)) (s.modeExpectation g) := by
  let F (n : ℕ) (t : SectorSpectralTrial ⟨n, L⟩ v) := t.modeExpectation g
  have hs (n : ℕ) (hn : 0 < s.numberWeight n) := (s.sector n hn).modeExpectation_hasSum hD₀ hg hD
  have hF : Summable (s.weightedSectorObservable F) := by
    refine s.weightedSectorObservable_summable_of_le (hE.mul_left D)
      (fun n ↦ mul_nonneg hD₀ (s.weightedSectorEnergy_nonneg n))
      (fun n hn ↦ (hs n hn).2.2.1) (fun n hn ↦ ?_)
    rw [FockSpectralTrial.weightedSectorEnergy, dite_eq_left hn, mul_left_comm D]
    exact mul_le_mul_of_nonneg_left (hs n hn).2.2.2 hn.le
  have hRow (n : ℕ) : HasSum (fun k : Occupation n ↦ s.modeProbability ⟨n, k⟩ * occupationGapEnergy g k.counts)
      (s.weightedSectorObservable F n) := by
    by_cases hn : 0 < s.numberWeight n
    · simpa only [F, FockSpectralTrial.modeProbability,
        FockSpectralTrial.conditionalModeProbability, FockSpectralTrial.weightedSectorObservable,
        dite_eq_left hn, mul_assoc] using (hs n hn).2.1.mul_left (s.numberWeight n)
    · have hz := le_antisymm (not_lt.1 hn) (s.numberWeight_nonneg n)
      simp [FockSpectralTrial.modeProbability, FockSpectralTrial.weightedSectorObservable, hz]
  have h := hasSum_sigma_of_nonneg_rows
    (fun k : GrandOccupation ↦ mul_nonneg (s.modeProbability_nonneg k) (occupationGapEnergy_nonneg hg k.2.counts))
    hRow hF.hasSum
  change HasSum _ (∑' k, s.modeProbability k * occupationGapEnergy g k.2.counts)
  rw [h.tsum_eq]
  exact hF.hasSum

end
end BoseEinstein
