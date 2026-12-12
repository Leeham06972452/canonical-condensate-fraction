import BoseEinstein.PhysicalSpectralTrialFreeEnergy
import BoseEinstein.CuttingNumberMixtureComparison

/-!
# Thermodynamic comparison for number-diagonal Fock spectral trials
-/

namespace BoseEinstein

open Filter
open scoped Topology InnerProductSpace

noncomputable section

/-- A finite-energy density matrix in a fixed physical particle sector,
given by the weights and vectors of its spectral resolution. -/
structure SectorSpectralTrial (b : Box) (v : Interaction) where
  Index : Type
  state : Index → hilbertFormDomain b v
  orthonormal_state : Orthonormal ℂ (formEmbedding b v ∘ state)
  weight : Index → ℝ
  weight_nonneg : ∀ i, 0 ≤ weight i
  weight_sum : HasSum weight 1
  energy_summable : Summable (fun i ↦ weight i * quadraticEnergy b v (hilbertJetEquiv b (state i).val))

def SectorSpectralTrial.energy {b : Box} {v : Interaction} (s : SectorSpectralTrial b v) : ℝ :=
  ∑' i, s.weight i * quadraticEnergy b v (hilbertJetEquiv b (s.state i).val)

def SectorSpectralTrial.entropy {b : Box} {v : Interaction} (s : SectorSpectralTrial b v) : ℝ :=
  ∑' i, Real.negMulLog (s.weight i)

theorem SectorSpectralTrial.canonicalFreeEnergy_le {b : Box} {v : Interaction}
    (s : SectorSpectralTrial b v) (T : Temperature) :
    0 < interactionPartitionFunction b v T ∧ Summable (fun i ↦ Real.negMulLog (s.weight i)) ∧
      canonicalFreeEnergy b v T ≤ s.energy - T.val * s.entropy :=
  canonicalFreeEnergy_le_orthonormal_trial b v T s.state s.orthonormal_state s.weight
    s.weight_nonneg s.weight_sum s.energy_summable.hasSum

private theorem SectorSpectralTrial.entropy_nonneg {b : Box} {v : Interaction}
    (s : SectorSpectralTrial b v) : 0 ≤ s.entropy :=
  tsum_nonneg (fun i ↦ Real.negMulLog_nonneg (s.weight_nonneg i)
    (le_hasSum s.weight_sum i (fun j _ ↦ s.weight_nonneg j)))

/-- Finite-number-mean gauge invariant Fock trials, described by their
sector weights and the physical sector spectral resolutions. -/
structure FockSpectralTrial (L : SideLength) (v : Interaction) where
  numberWeight : ℕ → ℝ
  numberWeight_nonneg : ∀ n, 0 ≤ numberWeight n
  numberWeight_sum : HasSum numberWeight 1
  number_summable : Summable (fun n ↦ numberWeight n * (n : ℝ))
  sector : ∀ n, 0 < numberWeight n → SectorSpectralTrial ⟨n, L⟩ v

def FockSpectralTrial.meanParticles {L : SideLength} {v : Interaction} (s : FockSpectralTrial L v) : ℝ :=
  ∑' n, s.numberWeight n * (n : ℝ)

def FockSpectralTrial.weightedSectorEnergy {L : SideLength} {v : Interaction} (s : FockSpectralTrial L v) (n : ℕ) : ℝ :=
  if hn : 0 < s.numberWeight n then s.numberWeight n * (s.sector n hn).energy else 0

def FockSpectralTrial.weightedSectorEntropy {L : SideLength} {v : Interaction} (s : FockSpectralTrial L v) (n : ℕ) : ℝ :=
  if hn : 0 < s.numberWeight n then s.numberWeight n * (s.sector n hn).entropy else 0

/-- Energy minus temperature times the entropy of the number-diagonal
spectrum, including the Shannon entropy of the sector weights. -/
def FockSpectralTrial.freeEnergy {L : SideLength} {v : Interaction}
    (s : FockSpectralTrial L v) (T : Temperature) : ℝ :=
  (∑' n, s.weightedSectorEnergy n) - T.val *
    ((∑' n, Real.negMulLog (s.numberWeight n)) + (∑' n, s.weightedSectorEntropy n))

theorem FockSpectralTrial.partition_pos {L : SideLength} {v : Interaction}
    (s : FockSpectralTrial L v) (T : Temperature) {n : ℕ} (hn : 0 < s.numberWeight n) :
    0 < interactionPartitionFunction ⟨n, L⟩ v T :=
  ((s.sector n hn).canonicalFreeEnergy_le T).1

set_option maxHeartbeats 1200000 in
/-- Replacing each occupied sector by its canonical Gibbs state bounds the
free energy from below and preserves the number weights. -/
theorem FockSpectralTrial.canonicalMixture_freeEnergy_le {L : SideLength} {v : Interaction}
    (s : FockSpectralTrial L v) (T : Temperature) (hE : Summable s.weightedSectorEnergy) :
    Summable (fun n ↦ s.numberWeight n * canonicalFreeEnergy ⟨n, L⟩ v T) ∧
      Summable s.weightedSectorEntropy ∧
      (∑' n, s.numberWeight n * canonicalFreeEnergy ⟨n, L⟩ v T) -
        T.val * (∑' n, Real.negMulLog (s.numberWeight n)) ≤ s.freeEnergy T := by
  let p := s.numberWeight
  let F (n : ℕ) := p n * canonicalFreeEnergy ⟨n, L⟩ v T
  let B (n : ℕ) := T.val * Real.log 2 * (p n * (n : ℝ)) + (T.val * oneParticleHeatTrace L T) * p n
  have hB : Summable B := (s.number_summable.mul_left (T.val * Real.log 2)).add
    (s.numberWeight_sum.summable.mul_left (T.val * oneParticleHeatTrace L T))
  have hLo (n) : -B n ≤ F n := by
    by_cases hn : 0 < p n
    · have h := mul_le_mul_of_nonneg_left
        (canonicalFreeEnergy_ge_fugacity_affine ⟨n, L⟩ v T (s.partition_pos T hn)) hn.le
      exact le_trans (show -B n = p n * -(T.val * Real.log 2 * (n : ℝ) + T.val * oneParticleHeatTrace L T) by
        dsimp only [B]; ring).le h
    · have hz : p n = 0 := le_antisymm (not_lt.1 hn) (s.numberWeight_nonneg n)
      simp only [B, F, hz, zero_mul, mul_zero, add_zero, neg_zero, le_rfl]
  have hHi (n) : F n ≤ s.weightedSectorEnergy n - T.val * s.weightedSectorEntropy n := by
    by_cases hn : 0 < s.numberWeight n
    · have h := mul_le_mul_of_nonneg_left ((s.sector n hn).canonicalFreeEnergy_le T).2.2 hn.le
      simpa only [F, p, FockSpectralTrial.weightedSectorEnergy, FockSpectralTrial.weightedSectorEntropy,
        dite_eq_left hn, mul_sub, mul_left_comm (s.numberWeight n) T.val] using h
    · have hz := le_antisymm (not_lt.1 hn) (s.numberWeight_nonneg n)
      simp [F, p, FockSpectralTrial.weightedSectorEnergy, FockSpectralTrial.weightedSectorEntropy, hz]
  have hS₀ (n) : 0 ≤ s.weightedSectorEntropy n := by
    by_cases hn : 0 < s.numberWeight n
    · simpa only [FockSpectralTrial.weightedSectorEntropy, dite_eq_left hn] using
        mul_nonneg hn.le (s.sector n hn).entropy_nonneg
    · simp only [FockSpectralTrial.weightedSectorEntropy, dite_eq_right hn, le_rfl]
  have hS : Summable s.weightedSectorEntropy := ((hE.add hB).div_const T.val).of_nonneg_of_le hS₀
    (fun n ↦ (le_div_iff₀ T.property).2 (by
      rw [mul_comm (s.weightedSectorEntropy n)]
      linarith only [hLo n, hHi n]))
  have hUp := hE.sub (hS.mul_left T.val)
  have hFB : Summable (fun n ↦ F n + B n) := (hUp.add hB).of_nonneg_of_le
    (fun n ↦ by linarith only [hLo n]) (fun n ↦ add_le_add (hHi n) le_rfl)
  have hF : Summable F := (hFB.sub hB).congr (fun n ↦ by ring)
  have h := hF.tsum_le_tsum hHi hUp
  rw [hE.tsum_sub (hS.mul_left T.val), hS.tsum_mul_left] at h
  refine ⟨hF, hS, ?_⟩
  change (∑' n, F n) - T.val * (∑' n, Real.negMulLog (p n)) ≤ _
  unfold FockSpectralTrial.freeEnergy
  rw [mul_add]
  linarith only [h]

/-- Thermodynamic free energy is no larger than a frequently attained
specific free energy of number-diagonal physical Fock trials. -/
theorem canonicalBulkFreeEnergy_le_of_frequently_fockSpectralTrial {α : Type*} {l : Filter α}
    (L : α → SideLength) (v : Interaction) (T : Temperature) (s : ∀ a, FockSpectralTrial (L a) v)
    {r D d A : ℝ} (hr : confinementRange v < r) (hPacking : 54 * r ^ 3 * D ≤ 1) (hd : d ∈ Set.Ioo 0 D)
    (hL : Tendsto (fun a ↦ (L a).val) l atTop)
    (hMean : Tendsto (fun a ↦ (s a).meanParticles / (L a).val ^ 3) l (𝓝 d))
    (hEnergy : ∀ᶠ a in l, Summable (s a).weightedSectorEnergy)
    (hUpper : ∃ᶠ a in l, (s a).freeEnergy T / (L a).val ^ 3 ≤ A) :
    canonicalBulkFreeEnergy v T d ≤ A := by
  let p (a : α) := (s a).numberWeight
  let E (a : α) := ∑' n, p a n * canonicalFreeEnergy ⟨n, L a⟩ v T
  have H := hEnergy.mono (fun a ha ↦ (s a).canonicalMixture_freeEnergy_le T ha)
  refine canonicalBulkFreeEnergy_le_of_frequently_numberMixture L p (fun a ↦ (s a).meanParticles) E
    v T hr hPacking hd hL hMean ?_ ?_
  · exact H.mono (fun a h ↦ ⟨(s a).numberWeight_nonneg, (s a).numberWeight_sum,
      (s a).number_summable.hasSum, h.1.hasSum, (fun _ ↦ (s a).partition_pos T)⟩)
  · exact (hUpper.and_eventually H).mono (fun a ⟨hu, hc⟩ ↦
      (div_le_div_of_nonneg_right hc.2.2 (pow_nonneg (L a).property.le _)).trans hu)

end
end BoseEinstein
