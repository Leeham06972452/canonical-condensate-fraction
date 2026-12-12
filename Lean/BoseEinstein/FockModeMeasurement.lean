import BoseEinstein.SectorModeMeasurement
import BoseEinstein.IdealOccupationTilt

/-!
# Plane-wave measurements at fluctuating particle number
-/

namespace BoseEinstein

noncomputable section

/-- The Fock occupation index consists of a number sector and its plane-wave
occupation. -/
abbrev GrandOccupation := Σ n : ℕ, Occupation n

theorem grandOccupation_counts_injective :
    Function.Injective (fun x : GrandOccupation ↦ x.2.counts) := by
  rintro ⟨n, x⟩ ⟨m, y⟩ h
  have hNumber : n = m := x.total.symm.trans
    ((congrArg (fun q : Mode →₀ ℕ ↦ q.sum (fun _ r ↦ r)) h).trans y.total)
  subst m
  have hx : x = y := by cases x; cases y; simp_all
  exact congrArg (Sigma.mk n) hx

private def oneModeOccupation (n : ℕ) : Occupation n :=
  ⟨Finsupp.single 0 n, Finsupp.sum_single_index rfl⟩

/-- Conditional plane-wave weights in a number sector. The zero-weight
sectors use a single normalized reference occupation. -/
def FockSpectralTrial.conditionalModeProbability {L : SideLength} {v : Interaction}
    (s : FockSpectralTrial L v) (n : ℕ) (k : Occupation n) : ℝ := by
  classical
  exact if h : 0 < s.numberWeight n then (s.sector n h).modeProbability k
    else if k = oneModeOccupation n then 1 else 0

theorem FockSpectralTrial.conditionalModeProbability_nonneg {L : SideLength} {v : Interaction}
    (s : FockSpectralTrial L v) (n : ℕ) (k : Occupation n) : 0 ≤ s.conditionalModeProbability n k := by
  unfold FockSpectralTrial.conditionalModeProbability
  split
  · exact SectorSpectralTrial.modeProbability_nonneg _ _
  · split <;> norm_num

theorem FockSpectralTrial.conditionalModeProbability_hasSum {L : SideLength} {v : Interaction}
    (s : FockSpectralTrial L v) (n : ℕ) : HasSum (s.conditionalModeProbability n) 1 := by
  classical
  by_cases hn : 0 < s.numberWeight n
  · exact (s.sector n hn).modeProbability_hasSum.congr_fun (fun k ↦ by
      simp only [FockSpectralTrial.conditionalModeProbability, dite_eq_left hn])
  · exact (hasSum_ite_eq (oneModeOccupation n) (1 : ℝ)).congr_fun (fun k ↦ by
      simp only [FockSpectralTrial.conditionalModeProbability, dite_eq_right hn])

/-- The joint probability of a number sector and plane-wave occupation. -/
def FockSpectralTrial.modeProbability {L : SideLength} {v : Interaction}
    (s : FockSpectralTrial L v) (k : GrandOccupation) : ℝ :=
  s.numberWeight k.1 * s.conditionalModeProbability k.1 k.2

theorem FockSpectralTrial.modeProbability_nonneg {L : SideLength} {v : Interaction}
    (s : FockSpectralTrial L v) (k : GrandOccupation) : 0 ≤ s.modeProbability k :=
  mul_nonneg (s.numberWeight_nonneg k.1) (s.conditionalModeProbability_nonneg k.1 k.2)

/-- Sum nonnegative entries indexed by a dependent sum via their row totals. -/
theorem hasSum_sigma_of_nonneg_rows {I : Type*} {Ω : I → Type*} {f : (Σ i, Ω i) → ℝ}
    {r : I → ℝ} {R : ℝ} (hf : ∀ x, 0 ≤ f x)
    (hRow : ∀ i, HasSum (fun k ↦ f ⟨i, k⟩) (r i)) (hR : HasSum r R) : HasSum f R := by
  have hF := (summable_sigma_of_nonneg hf).2
    ⟨fun i ↦ (hRow i).summable, hR.summable.congr (fun i ↦ (hRow i).tsum_eq.symm)⟩
  have hSum := hF.tsum_sigma' (fun i ↦ (hRow i).summable)
  have heq : (∑' x, f x) = R := hSum.trans ((tsum_congr (fun i ↦ (hRow i).tsum_eq)).trans hR.tsum_eq)
  exact heq ▸ hF.hasSum

theorem FockSpectralTrial.modeProbability_hasSum {L : SideLength} {v : Interaction}
    (s : FockSpectralTrial L v) : HasSum s.modeProbability 1 :=
  hasSum_sigma_of_nonneg_rows s.modeProbability_nonneg
    (fun n ↦ by simpa only [FockSpectralTrial.modeProbability, mul_one] using
      (s.conditionalModeProbability_hasSum n).mul_left (s.numberWeight n))
    s.numberWeight_sum

theorem FockSpectralTrial.modeMeanParticles_hasSum {L : SideLength} {v : Interaction}
    (s : FockSpectralTrial L v) :
    HasSum (fun k : GrandOccupation ↦ s.modeProbability k * (k.1 : ℝ)) s.meanParticles := by
  refine hasSum_sigma_of_nonneg_rows (fun k ↦ mul_nonneg (s.modeProbability_nonneg k) (Nat.cast_nonneg _))
    (fun n ↦ ?_) s.number_summable.hasSum
  have h : HasSum (fun k ↦ s.modeProbability ⟨n, k⟩) (s.numberWeight n) := by
    simpa only [FockSpectralTrial.modeProbability, mul_one] using
      (s.conditionalModeProbability_hasSum n).mul_left (s.numberWeight n)
  exact h.mul_right (n : ℝ)

/-- The kinetic expectation is summable in the joint number and occupation
measurement whenever the Fock spectral state has finite energy. -/
theorem FockSpectralTrial.modeMeanKinetic_summable {L : SideLength} {v : Interaction}
    (s : FockSpectralTrial L v) (hE : Summable s.weightedSectorEnergy) :
    Summable (fun k : GrandOccupation ↦ s.modeProbability k * occupationKineticEnergy L k.2) := by
  let f (k : GrandOccupation) := s.modeProbability k * occupationKineticEnergy L k.2
  have hF (k : GrandOccupation) : 0 ≤ f k :=
    mul_nonneg (s.modeProbability_nonneg k) (occupationKineticEnergy_nonneg L k.2)
  have hRow (n : ℕ) : Summable (fun k : Occupation n ↦ f ⟨n, k⟩) ∧
      (∑' k : Occupation n, f ⟨n, k⟩) ≤ s.weightedSectorEnergy n := by
    by_cases hn : 0 < s.numberWeight n
    · have h := (s.sector n hn).modeMeanKinetic_le_energy
      have hEq (k : Occupation n) :
          f ⟨n, k⟩ = s.numberWeight n * ((s.sector n hn).modeProbability k * occupationKineticEnergy L k) := by
        simp only [f, FockSpectralTrial.modeProbability, FockSpectralTrial.conditionalModeProbability,
          dite_eq_left hn, mul_assoc]
      simp_rw [hEq]
      refine ⟨h.1.mul_left _, ?_⟩
      rw [tsum_mul_left, FockSpectralTrial.weightedSectorEnergy, dite_eq_left hn]
      exact mul_le_mul_of_nonneg_left h.2 hn.le
    · have hz : s.numberWeight n = 0 := le_antisymm (not_lt.1 hn) (s.numberWeight_nonneg n)
      simp [f, FockSpectralTrial.modeProbability, FockSpectralTrial.weightedSectorEnergy, hz]
  exact (summable_sigma_of_nonneg hF).2
    ⟨fun n ↦ (hRow n).1, hE.of_nonneg_of_le (fun n ↦ tsum_nonneg (fun k ↦ hF ⟨n, k⟩))
      (fun n ↦ (hRow n).2)⟩

/-- An affine upper bound on a dispersion gives an affine bound on its
occupation gap energy in a fixed particle sector. -/
theorem occupationGapEnergy_le_affine_kinetic (L : SideLength) {N : ℕ} (n : Occupation N)
    {g : Mode → ℝ} {A B : ℝ} (hG : ∀ k, g k ≤ A * momentumNorm L k ^ 2 + B) :
    occupationGapEnergy g n.counts ≤ A * occupationKineticEnergy L n + B * (N : ℝ) := by
  have hN : (∑ k ∈ n.counts.support, (n.counts k : ℝ)) = (N : ℝ) := by
    exact_mod_cast (show (∑ k ∈ n.counts.support, n.counts k) = N from n.total)
  calc
    _ ≤ occupationGapEnergy (fun k ↦ A * momentumNorm L k ^ 2 + B) n.counts :=
      occupationGapEnergy_mono hG n.counts
    _ = ∑ k ∈ n.counts.support, (A * ((n.counts k : ℝ) * momentumNorm L k ^ 2) + (n.counts k : ℝ) * B) :=
      Finset.sum_congr rfl (fun _ _ ↦ by ring)
    _ = _ := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, hN, occupationKineticEnergy_eq_sum, mul_comm (N : ℝ)]

/-- Any nonnegative gap with an affine kinetic upper bound has finite
expectation in the joint Fock measurement. -/
theorem FockSpectralTrial.modeGapEnergy_summable {L : SideLength} {v : Interaction}
    (s : FockSpectralTrial L v) (hE : Summable s.weightedSectorEnergy)
    {g : Mode → ℝ} (hg : ∀ k, 0 ≤ g k) {A B : ℝ}
    (hG : ∀ k, g k ≤ A * momentumNorm L k ^ 2 + B) :
    Summable (fun k : GrandOccupation ↦ s.modeProbability k * occupationGapEnergy g k.2.counts) := by
  have hS := ((s.modeMeanKinetic_summable hE).mul_left A).add
    (s.modeMeanParticles_hasSum.summable.mul_left B)
  exact hS.of_nonneg_of_le (fun k ↦ mul_nonneg (s.modeProbability_nonneg k) (occupationGapEnergy_nonneg hg k.2.counts))
    (fun k ↦ (mul_le_mul_of_nonneg_left (occupationGapEnergy_le_affine_kinetic L k.2 hG)
      (s.modeProbability_nonneg k)).trans_eq (by ring))

end
end BoseEinstein
