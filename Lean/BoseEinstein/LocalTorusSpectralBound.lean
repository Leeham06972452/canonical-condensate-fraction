import BoseEinstein.LocalTorusPhysicalBound
import BoseEinstein.SpectralObservableExpectation

/-!
# The multiple-occupation bound for physical spectral trials
-/

namespace BoseEinstein

open Filter MeasureTheory Set
open scoped InnerProductSpace

noncomputable section

private theorem highMomentumKinetic_bounds (L : SideLength) (P : ℝ) (k : Mode) :
    0 ≤ highMomentumKinetic L P k ∧ highMomentumKinetic L P k ≤
      rescaledKineticCoefficient * momentumNorm L k ^ 2 := by
  have h := mul_nonneg rescaledKineticCoefficient_pos.le (sq_nonneg (momentumNorm L k))
  unfold highMomentumKinetic
  split
  · exact ⟨h, le_rfl⟩
  · exact ⟨le_rfl, h⟩

private theorem lowMomentumMoment_le_kinetic (L : SideLength) {P : ℝ} (hP : 0 ≤ P)
    (j : ℕ) (k : Mode) :
    lowMomentumMoment L P j k ≤ P ^ (2 * j) * momentumNorm L k ^ 2 := by
  unfold lowMomentumMoment
  split
  · next hk =>
    rw [pow_add, mul_comm (P ^ (2 * j))]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (show 0 ≤ momentumNorm L k from Real.sqrt_nonneg _) hk _) (sq_nonneg _)
  · exact mul_nonneg (pow_nonneg hP _) (sq_nonneg _)

/-- The summed position expectation of the count of particles in multiply
occupied cells in a pure wave. -/
def localTorusGridMultipleCountMean (b : Box) (base : Fin 3 → ℝ) (l : ℝ)
    (I : Finset (Fin 3 → ℤ)) (ψ : ConfigurationL2 b) : ℝ :=
  ∑ k ∈ I, ∫ X, (localMultipleCount
    (localTorusPositionLift b.side ⁻¹' localHalfOpenCube (localGridOrigin base l k) l) X : ℝ) * ‖ψ X‖ ^ 2

private theorem localTorusGridMultipleCountMean_nonneg (b : Box) (base : Fin 3 → ℝ) (l : ℝ)
    (I : Finset (Fin 3 → ℤ)) (ψ : ConfigurationL2 b) :
    0 ≤ localTorusGridMultipleCountMean b base l I ψ :=
  Finset.sum_nonneg (fun _ _ ↦ integral_nonneg (fun _ ↦ mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)))

private theorem localTorusGridMultipleCountMean_le (b : Box) (base : Fin 3 → ℝ) (l : ℝ)
    (I : Finset (Fin 3 → ℤ)) (ψ : ConfigurationL2 b) (hψ : ‖ψ‖ = 1) :
    localTorusGridMultipleCountMean b base l I ψ ≤ (I.card : ℝ) * (b.particles : ℝ) := by
  have hNorm : (∫ X, ‖ψ X‖ ^ 2) = 1 := by
    calc
      _ = ∫ X, (⟪ψ X, ψ X⟫_ℂ).re :=
        integral_congr_ae (Eventually.of_forall (fun X ↦ (inner_self_eq_norm_sq (𝕜 := ℂ) (ψ X)).symm))
      _ = (⟪ψ, ψ⟫_ℂ).re := by
        rw [L2.inner_def]
        exact integral_re (L2.integrable_inner (𝕜 := ℂ) ψ ψ)
      _ = ‖ψ‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) ψ
      _ = 1 := by rw [hψ, one_pow]
  unfold localTorusGridMultipleCountMean
  rw [show (I.card : ℝ) * (b.particles : ℝ) = ∑ _k ∈ I, (b.particles : ℝ) by
    simp [nsmul_eq_mul]]
  refine Finset.sum_le_sum (fun k _ ↦ ?_)
  let Q := localTorusPositionLift b.side ⁻¹' localHalfOpenCube (localGridOrigin base l k) l
  have hQ : MeasurableSet Q := (measurePreserving_localTorusPositionLift b.side).measurable
    (measurableSet_localHalfOpenCube _ _)
  have hCount (X : Configuration b) : (localMultipleCount Q X : ℝ) ≤ (b.particles : ℝ) := by
    exact_mod_cast (localMultipleCount_le_labels Q X).trans_eq (Fintype.card_fin b.particles)
  have hInt := integrable_weighted_norm_sq _ (measurable_localMultipleCount_real hQ)
    (fun _ ↦ Nat.cast_nonneg _) hCount ψ
  have hInt' := integrable_weighted_norm_sq (μ := (volume : Measure (Configuration b)))
    (fun _ ↦ (b.particles : ℝ)) measurable_const (fun _ ↦ Nat.cast_nonneg _) (fun _ ↦ le_rfl) ψ
  change (∫ X, (localMultipleCount Q X : ℝ) * ‖ψ X‖ ^ 2) ≤ _
  calc
    _ ≤ ∫ X, (b.particles : ℝ) * ‖ψ X‖ ^ 2 :=
      integral_mono hInt hInt' (fun X ↦ mul_le_mul_of_nonneg_right (hCount X) (sq_nonneg _))
    _ = b.particles := by rw [integral_const_mul, hNorm, mul_one]

/-- Mean multiple-occupation count of a spectral state in a particle sector. -/
def SectorSpectralTrial.localGridMultipleCountMean {b : Box} {v : Interaction}
    (s : SectorSpectralTrial b v) (base : Fin 3 → ℝ) (l : ℝ) (I : Finset (Fin 3 → ℤ)) : ℝ :=
  ∑' i, s.weight i * localTorusGridMultipleCountMean b base l I (formEmbedding b v (s.state i)).val

/-- Mean physical interaction energy of the pairs sharing a selected cell. -/
def SectorSpectralTrial.localGridPairEnergyMean {b : Box} {v : Interaction}
    (s : SectorSpectralTrial b v) (base : Fin 3 → ℝ) (l : ℝ) (I : Finset (Fin 3 → ℤ)) : ℝ :=
  ∑' i, s.weight i * ∫ X, localTorusGridPairEnergy b base l I v X * ‖(formEmbedding b v (s.state i)).val X‖ ^ 2

theorem SectorSpectralTrial.localGridMultipleCountMean_hasSum {b : Box} {v : Interaction}
    (s : SectorSpectralTrial b v) (base : Fin 3 → ℝ) (l : ℝ) (I : Finset (Fin 3 → ℤ)) :
    HasSum (fun i ↦ s.weight i * localTorusGridMultipleCountMean b base l I (formEmbedding b v (s.state i)).val)
      (s.localGridMultipleCountMean base l I) ∧
    0 ≤ s.localGridMultipleCountMean base l I ∧
      s.localGridMultipleCountMean base l I ≤ (I.card : ℝ) * (b.particles : ℝ) := by
  let M : ℝ := (I.card : ℝ) * (b.particles : ℝ)
  let N (i : s.Index) := localTorusGridMultipleCountMean b base l I (formEmbedding b v (s.state i)).val
  have hBound := s.weight_sum.mul_right M
  have h₀ (i) : 0 ≤ s.weight i * N i := mul_nonneg (s.weight_nonneg i) (localTorusGridMultipleCountMean_nonneg _ _ _ _ _)
  have hLe (i) : s.weight i * N i ≤ s.weight i * M :=
    mul_le_mul_of_nonneg_left (localTorusGridMultipleCountMean_le b base l I _
      (s.orthonormal_state.norm_eq_one i)) (s.weight_nonneg i)
  have hS := hBound.summable.of_nonneg_of_le h₀ hLe
  exact ⟨hS.hasSum, tsum_nonneg h₀, (hS.tsum_le_tsum hLe hBound.summable).trans_eq
    (hBound.tsum_eq.trans (one_mul _))⟩

theorem SectorSpectralTrial.localGridPairEnergyMean_hasSum {b : Box} {v : Interaction}
    (s : SectorSpectralTrial b v) (base : Fin 3 → ℝ) (l : ℝ) (I : Finset (Fin 3 → ℤ)) :
    HasSum (fun i ↦ s.weight i * ∫ X, localTorusGridPairEnergy b base l I v X * ‖(formEmbedding b v (s.state i)).val X‖ ^ 2)
      (s.localGridPairEnergyMean base l I) ∧
    0 ≤ s.localGridPairEnergyMean base l I ∧ s.localGridPairEnergyMean base l I ≤ s.energy := by
  let U (i : s.Index) := ∫ X, localTorusGridPairEnergy b base l I v X * ‖(formEmbedding b v (s.state i)).val X‖ ^ 2
  have h₀ (i) : 0 ≤ s.weight i * U i := mul_nonneg (s.weight_nonneg i)
    (integral_nonneg (fun X ↦ mul_nonneg (localTorusGridPairEnergy_nonneg b base l I v X) (sq_nonneg _)))
  have hLe (i) : s.weight i * U i ≤ s.weight i * quadraticEnergy b v (hilbertJetEquiv b (s.state i).val) :=
    mul_le_mul_of_nonneg_left (integral_localTorusGridPairEnergy_le b base l I v _) (s.weight_nonneg i)
  have hS := s.energy_summable.of_nonneg_of_le h₀ hLe
  exact ⟨hS.hasSum, tsum_nonneg h₀, hS.tsum_le_tsum hLe s.energy_summable⟩

set_option maxHeartbeats 1800000 in
/-- The position and interaction means of a spectral trial satisfy the
local grid bound with the measured occupation-basis momentum moments. -/
theorem exists_localTorusMultipleGrid_sectorSpectral_bound (f : ℝ → ℝ) (hf : Measurable f)
    (hf₀ : ∀ r, 0 ≤ f r) {M R₀ : ℝ} (hM : ∀ r, ‖f r‖ ≤ M) (hSupp : ∀ r, R₀ < r → f r = 0)
    (hPos : 0 < ∫ x : Fin 3 → ℝ, f (positionDisplacementNorm x)) :
    ∃ A B C : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ 0 ≤ C ∧
      ∀ (L : SideLength) (n : ℕ) (base : Fin 3 → ℝ) (I : Finset (Fin 3 → ℤ)) {l u : ℝ},
      0 < l → 0 < u → u ≤ l → u * R₀ ≤ l / 2 →
      (∀ k ∈ I, localGridEnlargedCube (localGridOrigin base l k) l ⊆ localHalfOpenCube 0 L.val) →
      ∀ (P : ℝ), 0 ≤ P → ∀ (v : Interaction), LocalTorusComparisonProfile v f u R₀ →
      ∀ s : SectorSpectralTrial ⟨n, L⟩ v,
      (u / l ^ 3) * s.localGridMultipleCountMean base l I ≤
        A * s.localGridPairEnergyMean base l I + B * s.modeExpectation (highMomentumKinetic L P) +
        (C * u / l) * (s.modeExpectation (lowMomentumMoment L P 0) +
          l ^ 2 * s.modeExpectation (lowMomentumMoment L P 1) +
          l ^ 4 * s.modeExpectation (lowMomentumMoment L P 2)) := by
  obtain ⟨A, B, C, hA, hB, hC, hPhysical⟩ :=
    exists_localTorusMultipleGrid_physical_bound f hf hf₀ hM hSupp hPos
  refine ⟨A, B, C, hA, hB, hC, fun L n base I l u hl hu hul hRad hFit P hP v hProfile s ↦ ?_⟩
  have hCount := s.localGridMultipleCountMean_hasSum base l I
  have hPair := s.localGridPairEnergyMean_hasSum base l I
  have hHigh := s.modeExpectation_hasSum rescaledKineticCoefficient_pos.le
    (fun k ↦ (highMomentumKinetic_bounds L P k).1) (fun k ↦ (highMomentumKinetic_bounds L P k).2)
  have hLow (j : ℕ) := s.modeExpectation_hasSum (pow_nonneg hP (2 * j))
    (lowMomentumMoment_nonneg L P j) (lowMomentumMoment_le_kinetic L hP j)
  cases n with
  | zero =>
    have hZero := le_antisymm (hCount.2.2.trans_eq (by simp)) hCount.2.1
    rw [hZero, mul_zero]
    exact add_nonneg (add_nonneg (mul_nonneg hA hPair.2.1) (mul_nonneg hB hHigh.2.2.1))
      (mul_nonneg (div_nonneg (mul_nonneg hC hu.le) hl.le) (add_nonneg
        (add_nonneg (hLow 0).2.2.1 (mul_nonneg (sq_nonneg _) (hLow 1).2.2.1))
        (mul_nonneg (pow_nonneg hl.le _) (hLow 2).2.2.1)))
  | succ n =>
    have hLeft := hCount.1.mul_left (u / l ^ 3)
    have hLowSum := ((hLow 0).1.add ((hLow 1).1.mul_left (l ^ 2))).add ((hLow 2).1.mul_left (l ^ 4))
    have hRight := ((hPair.1.mul_left A).add (hHigh.1.mul_left B)).add (hLowSum.mul_left (C * u / l))
    rw [← hLeft.tsum_eq, ← hRight.tsum_eq]
    refine hLeft.summable.tsum_le_tsum (fun i ↦ ?_) hRight.summable
    have hw := (mem_hilbertFormDomain _ v (s.state i).val).1 (s.state i).property
    have h := hPhysical L base I hl hu hul hRad hFit P hP v hProfile _ hw
    change (u / l ^ 3) * localTorusGridMultipleCountMean _ base l I (formEmbedding _ v (s.state i)).val ≤ _ at h
    convert mul_le_mul_of_nonneg_left h (s.weight_nonneg i) using 1 <;>
      simp only [formEmbedding_val, localTorusSliceBox] <;> ring

/-- Mean multiple-occupation count for a number-diagonal Fock spectral trial. -/
def FockSpectralTrial.localGridMultipleCountMean {L : SideLength} {v : Interaction}
    (s : FockSpectralTrial L v) (base : Fin 3 → ℝ) (l : ℝ) (I : Finset (Fin 3 → ℤ)) : ℝ :=
  ∑' n, s.weightedSectorObservable (fun _ t ↦ t.localGridMultipleCountMean base l I) n

/-- Mean physical interaction energy of pairs sharing a selected cell in a
number-diagonal Fock spectral trial. -/
def FockSpectralTrial.localGridPairEnergyMean {L : SideLength} {v : Interaction}
    (s : FockSpectralTrial L v) (base : Fin 3 → ℝ) (l : ℝ) (I : Finset (Fin 3 → ℤ)) : ℝ :=
  ∑' n, s.weightedSectorObservable (fun _ t ↦ t.localGridPairEnergyMean base l I) n

theorem FockSpectralTrial.localGridMultipleCountMean_hasSum {L : SideLength} {v : Interaction}
    (s : FockSpectralTrial L v) (base : Fin 3 → ℝ) (l : ℝ) (I : Finset (Fin 3 → ℤ)) :
    HasSum (s.weightedSectorObservable (fun _ t ↦ t.localGridMultipleCountMean base l I))
      (s.localGridMultipleCountMean base l I) := by
  refine (s.weightedSectorObservable_summable_of_le (s.number_summable.mul_left (I.card : ℝ))
    (fun n ↦ mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (s.numberWeight_nonneg n) (Nat.cast_nonneg _)))
    (fun n hn ↦ ((s.sector n hn).localGridMultipleCountMean_hasSum base l I).2.1)
    (fun n hn ↦ ?_)).hasSum
  rw [mul_left_comm (I.card : ℝ)]
  exact mul_le_mul_of_nonneg_left ((s.sector n hn).localGridMultipleCountMean_hasSum base l I).2.2 hn.le

theorem FockSpectralTrial.localGridPairEnergyMean_hasSum {L : SideLength} {v : Interaction}
    (s : FockSpectralTrial L v) (hE : Summable s.weightedSectorEnergy)
    (base : Fin 3 → ℝ) (l : ℝ) (I : Finset (Fin 3 → ℤ)) :
    HasSum (s.weightedSectorObservable (fun _ t ↦ t.localGridPairEnergyMean base l I))
      (s.localGridPairEnergyMean base l I) := by
  refine (s.weightedSectorObservable_summable_of_le hE s.weightedSectorEnergy_nonneg
    (fun n hn ↦ ((s.sector n hn).localGridPairEnergyMean_hasSum base l I).2.1)
    (fun n hn ↦ ?_)).hasSum
  rw [FockSpectralTrial.weightedSectorEnergy, dite_eq_left hn]
  exact mul_le_mul_of_nonneg_left ((s.sector n hn).localGridPairEnergyMean_hasSum base l I).2.2 hn.le

set_option maxHeartbeats 1800000 in
/-- The multiple-occupation inequality for number-diagonal Fock spectral
trials of finite mean number and finite energy. -/
theorem exists_localTorusMultipleGrid_fockSpectral_bound (f : ℝ → ℝ) (hf : Measurable f)
    (hf₀ : ∀ r, 0 ≤ f r) {M R₀ : ℝ} (hM : ∀ r, ‖f r‖ ≤ M) (hSupp : ∀ r, R₀ < r → f r = 0)
    (hPos : 0 < ∫ x : Fin 3 → ℝ, f (positionDisplacementNorm x)) :
    ∃ A B C : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ 0 ≤ C ∧
      ∀ (L : SideLength) (base : Fin 3 → ℝ) (I : Finset (Fin 3 → ℤ)) {l u : ℝ},
      0 < l → 0 < u → u ≤ l → u * R₀ ≤ l / 2 →
      (∀ k ∈ I, localGridEnlargedCube (localGridOrigin base l k) l ⊆ localHalfOpenCube 0 L.val) →
      ∀ (P : ℝ), 0 ≤ P → ∀ (v : Interaction), LocalTorusComparisonProfile v f u R₀ →
      ∀ s : FockSpectralTrial L v, Summable s.weightedSectorEnergy →
      (u / l ^ 3) * s.localGridMultipleCountMean base l I ≤
        A * s.localGridPairEnergyMean base l I + B * s.modeExpectation (highMomentumKinetic L P) +
        (C * u / l) * (s.modeExpectation (lowMomentumMoment L P 0) +
          l ^ 2 * s.modeExpectation (lowMomentumMoment L P 1) +
          l ^ 4 * s.modeExpectation (lowMomentumMoment L P 2)) := by
  obtain ⟨A, B, C, hA, hB, hC, hSector⟩ :=
    exists_localTorusMultipleGrid_sectorSpectral_bound f hf hf₀ hM hSupp hPos
  refine ⟨A, B, C, hA, hB, hC, fun L base I l u hl hu hul hRad hFit P hP v hProfile s hE ↦ ?_⟩
  have hCount := s.localGridMultipleCountMean_hasSum base l I
  have hPair := s.localGridPairEnergyMean_hasSum hE base l I
  have hHigh := s.modeExpectation_hasSum_sectors hE rescaledKineticCoefficient_pos.le
    (fun k ↦ (highMomentumKinetic_bounds L P k).1) (fun k ↦ (highMomentumKinetic_bounds L P k).2)
  have hLow (j : ℕ) := s.modeExpectation_hasSum_sectors hE (pow_nonneg hP (2 * j))
    (lowMomentumMoment_nonneg L P j) (lowMomentumMoment_le_kinetic L hP j)
  have hLeft := hCount.mul_left (u / l ^ 3)
  have hLowSum := ((hLow 0).add ((hLow 1).mul_left (l ^ 2))).add ((hLow 2).mul_left (l ^ 4))
  have hRight := ((hPair.mul_left A).add (hHigh.mul_left B)).add (hLowSum.mul_left (C * u / l))
  rw [← hLeft.tsum_eq, ← hRight.tsum_eq]
  refine hLeft.summable.tsum_le_tsum (fun n ↦ ?_) hRight.summable
  by_cases hn : 0 < s.numberWeight n
  · have h := hSector L n base I hl hu hul hRad hFit P hP v hProfile (s.sector n hn)
    convert mul_le_mul_of_nonneg_left h hn.le using 1 <;>
      simp only [FockSpectralTrial.weightedSectorObservable, dite_eq_left hn] <;> ring
  · simp [FockSpectralTrial.weightedSectorObservable, hn]

/-- Mean full interaction energy in a particle sector. -/
def SectorSpectralTrial.pairEnergyMean {b : Box} {v : Interaction}
    (s : SectorSpectralTrial b v) : ℝ :=
  ∑' i, s.weight i * ∫ X, v.pairEnergy b X * ‖(formEmbedding b v (s.state i)).val X‖ ^ 2

theorem SectorSpectralTrial.pairEnergyMean_hasSum {b : Box} {v : Interaction}
    (s : SectorSpectralTrial b v) :
    HasSum (fun i ↦ s.weight i * ∫ X, v.pairEnergy b X * ‖(formEmbedding b v (s.state i)).val X‖ ^ 2)
      s.pairEnergyMean ∧ 0 ≤ s.pairEnergyMean ∧ s.pairEnergyMean ≤ s.energy := by
  let U (i : s.Index) := ∫ X, v.pairEnergy b X * ‖(formEmbedding b v (s.state i)).val X‖ ^ 2
  have h₀ (i) : 0 ≤ s.weight i * U i := mul_nonneg (s.weight_nonneg i)
    (integral_nonneg (fun X ↦ mul_nonneg (v.pairEnergy_nonneg b X) (sq_nonneg _)))
  have hLe (i) : s.weight i * U i ≤ s.weight i * quadraticEnergy b v (hilbertJetEquiv b (s.state i).val) :=
    mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (Finset.sum_nonneg (fun _ _ ↦ sq_nonneg _))) (s.weight_nonneg i)
  have hS := s.energy_summable.of_nonneg_of_le h₀ hLe
  exact ⟨hS.hasSum, tsum_nonneg h₀, hS.tsum_le_tsum hLe s.energy_summable⟩

theorem SectorSpectralTrial.localGridPairEnergyMean_le_pairEnergyMean {b : Box} {v : Interaction}
    (s : SectorSpectralTrial b v) (base : Fin 3 → ℝ) (l : ℝ) (I : Finset (Fin 3 → ℤ)) :
    s.localGridPairEnergyMean base l I ≤ s.pairEnergyMean :=
  (s.localGridPairEnergyMean_hasSum base l I).1.summable.tsum_le_tsum
    (fun i ↦ mul_le_mul_of_nonneg_left (integral_localTorusGridPairEnergy_le_pairEnergy b base l I v _) (s.weight_nonneg i))
    s.pairEnergyMean_hasSum.1.summable

/-- Mean full interaction energy in a number-diagonal Fock spectral trial. -/
def FockSpectralTrial.pairEnergyMean {L : SideLength} {v : Interaction}
    (s : FockSpectralTrial L v) : ℝ :=
  ∑' n, s.weightedSectorObservable (fun _ t ↦ t.pairEnergyMean) n

theorem FockSpectralTrial.pairEnergyMean_hasSum {L : SideLength} {v : Interaction}
    (s : FockSpectralTrial L v) (hE : Summable s.weightedSectorEnergy) :
    HasSum (s.weightedSectorObservable (fun _ t ↦ t.pairEnergyMean)) s.pairEnergyMean := by
  refine (s.weightedSectorObservable_summable_of_le hE s.weightedSectorEnergy_nonneg
    (fun n hn ↦ (s.sector n hn).pairEnergyMean_hasSum.2.1) (fun n hn ↦ ?_)).hasSum
  rw [FockSpectralTrial.weightedSectorEnergy, dite_eq_left hn]
  exact mul_le_mul_of_nonneg_left (s.sector n hn).pairEnergyMean_hasSum.2.2 hn.le

theorem FockSpectralTrial.localGridPairEnergyMean_le_pairEnergyMean {L : SideLength} {v : Interaction}
    (s : FockSpectralTrial L v) (hE : Summable s.weightedSectorEnergy)
    (base : Fin 3 → ℝ) (l : ℝ) (I : Finset (Fin 3 → ℤ)) :
    s.localGridPairEnergyMean base l I ≤ s.pairEnergyMean := by
  refine (s.localGridPairEnergyMean_hasSum hE base l I).summable.tsum_le_tsum
    (fun n ↦ ?_) (s.pairEnergyMean_hasSum hE).summable
  by_cases hn : 0 < s.numberWeight n
  · simpa only [FockSpectralTrial.weightedSectorObservable, dite_eq_left hn] using
      mul_le_mul_of_nonneg_left ((s.sector n hn).localGridPairEnergyMean_le_pairEnergyMean base l I) hn.le
  · simp [FockSpectralTrial.weightedSectorObservable, hn]

end
end BoseEinstein
