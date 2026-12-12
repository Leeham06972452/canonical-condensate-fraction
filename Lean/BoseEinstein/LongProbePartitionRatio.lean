import BoseEinstein.AdjacentFreeEnergyThermodynamic

/-!
# Partition ratios for long-path probe tests

Adjacent canonical free energies telescope over every removed particle.
For the perturbed sectors, maximality in the fugacity-weighted partition
functions gives the corresponding upper bound without a differentiability
assumption on the perturbed free energy.
-/

namespace BoseEinstein

noncomputable section

private theorem freeEnergy_sub_bounds (F : ℕ → ℝ) {m k : ℕ} {lower upper : ℝ}
    (h : ∀ i, m ≤ i → i < m + k → lower ≤ adjacentDifference F i ∧
      adjacentDifference F i ≤ upper) :
    (k : ℝ) * lower ≤ F (m + k) - F m ∧ F (m + k) - F m ≤ (k : ℝ) * upper := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hprev := ih fun i hi₁ hi₂ ↦ h i hi₁ (by omega)
    have hlast := h (m + k) (by omega) (by omega)
    change (k.succ : ℝ) * lower ≤ F (m + k + 1) - F m ∧
      F (m + k + 1) - F m ≤ (k.succ : ℝ) * upper
    rw [Nat.cast_succ]
    unfold adjacentDifference at hlast
    constructor
    · linarith only [hprev.1, hlast.1]
    · linarith only [hprev.2, hlast.2]

/-- If the adjacent chemical potentials are bounded through the removal window,
the canonical partition ratio has a bound with the same rate per particle. -/
theorem canonical_partitionRatio_bounds_of_adjacentFreeEnergy
    (b : Box) (v : Interaction) (T : Temperature) {j k : ℕ} (hk : k ≤ j)
    {lower upper : ℝ}
    (hBath : 0 < interactionPartitionFunction (b.withParticles (j - k)) v T)
    (hFull : 0 < interactionPartitionFunction (b.withParticles j) v T)
    (hAdjacent : ∀ i, j - k ≤ i → i < j →
      lower ≤ adjacentDifference (fun n ↦ canonicalFreeEnergy (b.withParticles n) v T) i ∧
      adjacentDifference (fun n ↦ canonicalFreeEnergy (b.withParticles n) v T) i ≤ upper) :
    Real.exp (T.val⁻¹ * k * lower) ≤
      interactionPartitionFunction (b.withParticles (j - k)) v T /
        interactionPartitionFunction (b.withParticles j) v T ∧
      interactionPartitionFunction (b.withParticles (j - k)) v T /
        interactionPartitionFunction (b.withParticles j) v T ≤
          Real.exp (T.val⁻¹ * k * upper) := by
  let F (n : ℕ) := canonicalFreeEnergy (b.withParticles n) v T
  let Z (n : ℕ) := interactionPartitionFunction (b.withParticles n) v T
  have h := freeEnergy_sub_bounds F (m := j - k) (k := k) (by
    simpa only [Nat.sub_add_cancel hk] using hAdjacent)
  rw [Nat.sub_add_cancel hk] at h
  have hT := T.property
  have hid : Real.log (Z (j - k) / Z j) = T.val⁻¹ * (F j - F (j - k)) := by
    rw [Real.log_div hBath.ne' hFull.ne']
    dsimp only [F, Z, canonicalFreeEnergy]
    field_simp [hT.ne']; ring
  have hZ : 0 < Z (j - k) / Z j := div_pos hBath hFull
  rw [← Real.exp_log hZ, hid]
  constructor
  · apply Real.exp_le_exp.mpr
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left h.1 (inv_nonneg.mpr hT.le)
  · apply Real.exp_le_exp.mpr
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left h.2 (inv_nonneg.mpr hT.le)

/-- Activity after cancellation of the common normalization of all sectors. -/
def longProbeSectorActivity (β μ : ℝ) (Y : ℕ → ℝ) (j : ℕ) : ℝ :=
  Real.exp (β * μ * j) * Y j

/-- Maximality of the sector gives the upper bound in terms of the removed length. -/
theorem longProbe_activePartitionRatio_le (Y : ℕ → ℝ) {β μ : ℝ} {j k : ℕ} (hk : k ≤ j)
    (hY : 0 < Y j)
    (hmax : longProbeSectorActivity β μ Y (j - k) ≤ longProbeSectorActivity β μ Y j) :
    Y (j - k) / Y j ≤ Real.exp (β * μ * k) := by
  rw [div_le_iff₀ hY]
  have hexp : Real.exp (β * μ * (j - k : ℕ)) * Real.exp (β * μ * k) = Real.exp (β * μ * j) := by
    rw [← Real.exp_add, Nat.cast_sub hk]
    congr 1
    ring
  apply le_of_mul_le_mul_left _ (Real.exp_pos (β * μ * (j - k : ℕ)))
  rw [← mul_assoc, hexp]
  exact hmax

/-- The unperturbed global supporting line controls removals of arbitrary
collections of closed cycles, including those outside the adjacent window. -/
theorem canonical_partitionRatio_le_of_support (b : Box) (v : Interaction) (T : Temperature)
    {j k : ℕ} {μ : ℝ}
    (hFull : 0 < interactionPartitionFunction (b.withParticles j) v T)
    (hBath : 0 ≤ interactionPartitionFunction (b.withParticles (j - k)) v T)
    (hsupport : canonicalFreeEnergy (b.withParticles j) v T - μ * k ≤
      canonicalFreeEnergy (b.withParticles (j - k)) v T) :
    interactionPartitionFunction (b.withParticles (j - k)) v T /
      interactionPartitionFunction (b.withParticles j) v T ≤ Real.exp (T.val⁻¹ * μ * k) := by
  rcases hBath.eq_or_lt with hzero | hpos
  · rw [← hzero, zero_div]
    exact Real.exp_nonneg _
  · have hT := T.property
    have hratio := div_pos hpos hFull
    rw [← Real.exp_log hratio]
    apply Real.exp_le_exp.mpr
    rw [Real.log_div hpos.ne' hFull.ne', mul_assoc, mul_comm T.val⁻¹,
      ← div_eq_mul_inv, le_div_iff₀ hT]
    simp only [canonicalFreeEnergy] at hsupport
    linarith only [hsupport]

end
end BoseEinstein
