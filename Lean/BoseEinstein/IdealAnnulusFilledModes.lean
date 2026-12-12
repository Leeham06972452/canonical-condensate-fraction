import BoseEinstein.IdealAnnulusDirichletWeights
import BoseEinstein.IdealAnnulusCellOccupation

/-!
# Occupations of a fixed Dirichlet particle sector

The thermal count vectors embed in the canonical sector by filling their
remaining particles into the ground mode. This embedding has the ideal
cell partition weight used in the pressure estimate.
-/

namespace BoseEinstein

open scoped BigOperators

noncomputable section

private def cappedThermalCounts {A : Finset Mode} {N : ℕ} (c : CappedModeCounts A N) : Mode →₀ ℕ :=
  ∑ i : A, Finsupp.single i.val (c.val i)

private theorem cappedThermalCounts_sum {A : Finset Mode} {N : ℕ} (c : CappedModeCounts A N)
    {E : Type*} [AddCommMonoid E] (w : Mode → ℕ → E) (hzero : ∀ k, w k 0 = 0)
    (hadd : ∀ k a b, w k (a + b) = w k a + w k b) :
    (cappedThermalCounts c).sum w = ∑ i : A, w i.val (c.val i) := by
  unfold cappedThermalCounts
  rw [← Finsupp.sum_finsetSum_index hzero hadd]
  exact Finset.sum_congr rfl fun i _ ↦ Finsupp.sum_single_index (hzero i.val)

private theorem cappedThermalCounts_apply_of_mem {A : Finset Mode} {N : ℕ} (c : CappedModeCounts A N)
    (k : A) : cappedThermalCounts c k.val = c.val k := by
  classical
  unfold cappedThermalCounts
  rw [Finsupp.finsetSum_apply, Fintype.sum_eq_single k, Finsupp.single_eq_same]
  intro i hi
  exact Finsupp.single_eq_of_ne (fun h ↦ hi (Subtype.ext h.symm))

private theorem cappedThermalCounts_apply_of_notMem {A : Finset Mode} {N : ℕ} (c : CappedModeCounts A N)
    {k : Mode} (hk : k ∉ A) : cappedThermalCounts c k = 0 := by
  classical
  unfold cappedThermalCounts
  rw [Finsupp.finsetSum_apply]
  exact Finset.sum_eq_zero fun i _ ↦ Finsupp.single_eq_of_ne (fun h ↦ hk (h.symm ▸ i.property))

/-- Add the remaining particles to one designated mode. -/
def CappedModeCounts.fillMode {A : Finset Mode} {N : ℕ} (c : CappedModeCounts A N) (g : Mode) :
    Occupation N where
  counts := cappedThermalCounts c + Finsupp.single g (N - ∑ i, c.val i)
  total := by
    rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl),
      cappedThermalCounts_sum c _ (fun _ ↦ rfl) (fun _ _ _ ↦ rfl), Finsupp.sum_single_index rfl]
    exact Nat.add_sub_of_le c.property

theorem CappedModeCounts.fillMode_counts_thermal {A : Finset Mode} {N : ℕ} (g : Mode) (hg : g ∉ A)
    (c : CappedModeCounts A N) (k : A) : (c.fillMode g).counts k.val = c.val k := by
  have hneq : k.val ≠ g := fun h ↦ hg (h ▸ k.property)
  change cappedThermalCounts c k.val + Finsupp.single g _ k.val = _
  rw [cappedThermalCounts_apply_of_mem c k, Finsupp.single_eq_of_ne hneq, add_zero]

theorem CappedModeCounts.fillMode_injective {A : Finset Mode} {N : ℕ} (g : Mode) (hg : g ∉ A) :
    Function.Injective (fun c : CappedModeCounts A N ↦ c.fillMode g) := by
  intro c d h
  apply Subtype.ext
  funext k
  exact (c.fillMode_counts_thermal g hg k).symm.trans
    ((congrArg (fun n : Occupation N ↦ n.counts k.val) h).trans (d.fillMode_counts_thermal g hg k))

theorem CappedModeCounts.fillMode_support_subset {A : Finset Mode} {N : ℕ} (g : Mode)
    (c : CappedModeCounts A N) : (c.fillMode g).counts.support ⊆ insert g A := by
  classical
  intro k hk
  by_contra h
  simp only [Finset.mem_insert, not_or] at h
  have hz : (c.fillMode g).counts k = 0 := by
    change cappedThermalCounts c k + Finsupp.single g _ k = _
    rw [cappedThermalCounts_apply_of_notMem c h.2, Finsupp.single_eq_of_ne h.1, add_zero]
  exact (Finsupp.mem_support_iff.1 hk) hz

theorem dirichletOccupationKineticEnergy_fillMode (L : SideLength) {A : Finset Mode} {N : ℕ}
    (g : Mode) (c : CappedModeCounts A N) :
    dirichletOccupationKineticEnergy L (c.fillMode g) =
      (∑ i : A, (c.val i : ℝ) * dirichletMomentumNorm L i.val ^ 2) +
      ((N - ∑ i, c.val i : ℕ) : ℝ) * dirichletMomentumNorm L g ^ 2 := by
  rw [dirichletOccupationKineticEnergy_eq_finsuppSum]
  let w (k : Mode) (n : ℕ) := (n : ℝ) * dirichletMomentumNorm L k ^ 2
  have hzero (k : Mode) : w k 0 = 0 := by simp only [w, Nat.cast_zero, zero_mul]
  have hadd (k : Mode) (a b : ℕ) : w k (a + b) = w k a + w k b := by
    simp only [w, Nat.cast_add, add_mul]
  change (cappedThermalCounts c + Finsupp.single g _).sum w = _
  rw [Finsupp.sum_add_index' hzero hadd, cappedThermalCounts_sum c w hzero hadd,
    Finsupp.sum_single_index (hzero g)]

/-- The actual filled Dirichlet occupations carry at least the ideal cell
weight, whose ground cost was charged to every particle. -/
theorem dirichletCellLowerWeight_le_filled_sum (b : Box) {β : ℝ} (hβ : 0 ≤ β) (r R : ℝ) :
    dirichletCellLowerWeight b β r R ≤
      ∑ c : CappedModeCounts (dirichletAnnulusModes b.side r R) b.particles,
        Real.exp (-(β * rescaledKineticCoefficient *
          dirichletOccupationKineticEnergy b.side (c.fillMode fun _ ↦ 1))) := by
  unfold dirichletCellLowerWeight cappedIdealPartition
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro c _
  rw [← Real.exp_add]
  apply Real.exp_le_exp.2
  rw [dirichletOccupationKineticEnergy_fillMode]
  have hground : 0 ≤ dirichletGroundGap b.side β := by
    unfold dirichletGroundGap
    exact mul_nonneg hβ (mul_nonneg rescaledKineticCoefficient_pos.le (by positivity))
  have hN : (↑(b.particles - ∑ i, c.val i : ℕ) : ℝ) * dirichletGroundGap b.side β ≤
      (b.particles : ℝ) * dirichletGroundGap b.side β :=
    mul_le_mul_of_nonneg_right (Nat.cast_le.2 (Nat.sub_le _ _)) hground
  have hE : dirichletGroundGap b.side β = β * rescaledKineticCoefficient *
      dirichletMomentumNorm b.side (fun _ ↦ 1) ^ 2 := by
    rw [← dirichletModeGap_one]
    unfold dirichletModeGap
    ring
  have hsum :
      β * rescaledKineticCoefficient * (∑ i, (c.val i : ℝ) * dirichletMomentumNorm b.side i.val ^ 2) =
        ∑ i, dirichletModeGap b.side β i.val * (c.val i : ℝ) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    unfold dirichletModeGap
    ring
  rw [mul_add, hsum, show β * rescaledKineticCoefficient *
      ((↑(b.particles - ∑ i, c.val i : ℕ) : ℝ) * dirichletMomentumNorm b.side (fun _ ↦ 1) ^ 2) =
        (↑(b.particles - ∑ i, c.val i : ℕ) : ℝ) * dirichletGroundGap b.side β by rw [hE]; ring]
  linarith only [hN]

end
end BoseEinstein
