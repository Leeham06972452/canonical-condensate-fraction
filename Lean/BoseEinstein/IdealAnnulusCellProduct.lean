import BoseEinstein.IdealAnnulusBesselTrace
import BoseEinstein.Rescaling
import BoseEinstein.TraceFromEigen

/-!
# Combining cell trials in the canonical limit

The Boltzmann weights of independent cells multiply. Fixing the total
particle count allows one cell with fewer particles, whose bounded cost
disappears after dividing by the thermodynamic volume.
-/

namespace BoseEinstein

open Filter
open scoped BigOperators Topology

noncomputable section

/-- For additive normalized energies, the product trial norm and trial
energy give the product of the individual Boltzmann terms. -/
theorem trialBoltzmannWeight_cellProduct {ι : Type*} [Fintype ι]
    (T : Temperature) (s e : ι → ℝ) (hs : ∀ i, 0 < s i) :
    trialBoltzmannWeight T (∏ i, s i) ((∏ i, s i) * (∑ i, e i / s i)) =
      ∏ i, trialBoltzmannWeight T (s i) (e i) := by
  have hp : 0 < ∏ i, s i := Finset.prod_pos (fun i _ ↦ hs i)
  simp only [trialBoltzmannWeight, Finset.prod_mul_distrib]
  rw [mul_div_cancel_left₀ _ hp.ne', ← Real.exp_sum, ← Finset.sum_div, Finset.sum_neg_distrib]

/-- Summing the weights over independent choices of a trial in each cell
gives the product of the local sums. -/
theorem sum_trialBoltzmannWeight_cellProduct {ι Ω : Type*} [Fintype ι] [DecidableEq ι] [Fintype Ω]
    (T : Temperature) (s e : ι → Ω → ℝ) (hs : ∀ i α, 0 < s i α) :
    (∑ α : ι → Ω,
      trialBoltzmannWeight T (∏ i, s i (α i)) ((∏ i, s i (α i)) * ∑ i, e i (α i) / s i (α i))) =
      ∏ i, ∑ α, trialBoltzmannWeight T (s i α) (e i α) := by
  calc
    _ = ∑ α : ι → Ω, ∏ i, trialBoltzmannWeight T (s i (α i)) (e i (α i)) :=
      Finset.sum_congr rfl fun α _ ↦ trialBoltzmannWeight_cellProduct T
        (fun i ↦ s i (α i)) (fun i ↦ e i (α i)) (fun i ↦ hs i (α i))
    _ = _ := (Fintype.prod_sum (fun i α ↦ trialBoltzmannWeight T (s i α) (e i α))).symm

/-- The number of complete fixed-particle cells per rescaled volume in
the thermodynamic limit. -/
theorem tendsto_fullCells_per_scaledVolume {ρ : ℝ} (hρ : 0 < ρ) {n : ℕ} (hn : 0 < n) :
    Tendsto (fun b : Box ↦ ((b.particles / n : ℕ) : ℝ) / (scaledBox hρ b).volume)
      (thermodynamic ρ) (𝓝 ((n : ℝ)⁻¹)) := by
  let V (b : Box) := (scaledBox hρ b).volume
  have hV : Tendsto V (thermodynamic ρ) atTop :=
    (tendsto_pow_atTop (by decide : (3 : ℕ) ≠ 0)).comp
      ((tendsto_side_thermodynamic 1).comp (tendsto_scaledBox hρ))
  have hd : Tendsto (fun b : Box ↦ (b.particles : ℝ) / V b) (thermodynamic ρ) (𝓝 1) :=
    (tendsto_density_thermodynamic 1).comp (tendsto_scaledBox hρ)
  have hrem : Tendsto (fun b : Box ↦ ((b.particles % n : ℕ) : ℝ) / V b) (thermodynamic ρ) (𝓝 0) := by
    have hbig : Tendsto (fun b : Box ↦ (n : ℝ) / V b) (thermodynamic ρ) (𝓝 0) := by
      simpa only [div_eq_mul_inv, mul_zero, Function.comp_apply] using
        (tendsto_const_nhds (x := (n : ℝ))).mul (tendsto_inv_atTop_zero.comp hV)
    exact squeeze_zero (fun b ↦ div_nonneg (Nat.cast_nonneg _) (scaledBox hρ b).volume_pos.le)
      (fun b ↦ div_le_div_of_nonneg_right (Nat.cast_le.2 (Nat.mod_lt b.particles hn).le)
        (scaledBox hρ b).volume_pos.le) hbig
  have hscale := (hd.sub hrem).div_const (n : ℝ)
  rw [sub_zero, one_div] at hscale
  refine hscale.congr' (Eventually.of_forall fun b ↦ ?_)
  have hquot : (b.particles : ℝ) - ((b.particles % n : ℕ) : ℝ) =
      (n : ℝ) * ((b.particles / n : ℕ) : ℝ) := by
    have h := congrArg (fun x : ℕ ↦ (x : ℝ)) (Nat.mod_add_div b.particles n)
    simp only [Nat.cast_add, Nat.cast_mul] at h
    linarith only [h]
  change ((b.particles : ℝ) / V b - ((b.particles % n : ℕ) : ℝ) / V b) / (n : ℝ) =
    ((b.particles / n : ℕ) : ℝ) / V b
  rw [← sub_div, hquot]
  field_simp [(Nat.cast_pos.2 hn : 0 < (n : ℝ)).ne', (scaledBox hρ b).volume_pos.ne']

/-- A fixed cell contribution to the canonical trace gives a lower
bound on the normalized log-partition function in the thermodynamic
limit. The remainder cell has a bounded contribution to the logarithm. -/
theorem eventually_logPartition_lower_of_cellProduct {ρ : ℝ} (hρ : 0 < ρ)
    (v : Interaction) (T : Temperature) {n : ℕ} (hn : 0 < n) {w : ℝ} (hw : 0 < w) (C : ℝ)
    (hLower : ∀ᶠ b in thermodynamic ρ,
      Real.exp (-C) * w ^ (b.particles / n) ≤ interactionPartitionFunction b v T) :
    ∀ ε > (0 : ℝ), ∀ᶠ b in thermodynamic ρ,
      Real.log w / (n : ℝ) ≤
        Real.log (interactionPartitionFunction b v T) / (scaledBox hρ b).volume + ε := by
  intro ε hε
  let V (b : Box) := (scaledBox hρ b).volume
  have hV : Tendsto V (thermodynamic ρ) atTop :=
    (tendsto_pow_atTop (by decide : (3 : ℕ) ≠ 0)).comp
      ((tendsto_side_thermodynamic 1).comp (tendsto_scaledBox hρ))
  have hC : Tendsto (fun b : Box ↦ (-C) / V b) (thermodynamic ρ) (𝓝 0) := by
    simpa only [div_eq_mul_inv, mul_zero, Function.comp_apply] using
      (tendsto_const_nhds (x := -C)).mul (tendsto_inv_atTop_zero.comp hV)
  have hLocal : Tendsto (fun b : Box ↦
      (-C) / V b + (((b.particles / n : ℕ) : ℝ) / V b) * Real.log w) (thermodynamic ρ)
      (𝓝 (Real.log w / (n : ℝ))) := by
    simpa only [zero_add, div_eq_mul_inv, mul_comm] using
      hC.add ((tendsto_fullCells_per_scaledVolume hρ hn).mul_const (Real.log w))
  filter_upwards [hLower, (tendsto_order.1 hLocal).1 _ (show Real.log w / (n : ℝ) - ε <
    Real.log w / (n : ℝ) from sub_lt_self _ hε)] with b hZ hlocal
  have hpos : 0 < Real.exp (-C) * w ^ (b.particles / n) :=
    mul_pos (Real.exp_pos _) (pow_pos hw _)
  have hlog := Real.log_le_log hpos hZ
  rw [Real.log_mul (Real.exp_pos _).ne' (pow_ne_zero _ hw.ne'), Real.log_exp, Real.log_pow] at hlog
  have hnorm := div_le_div_of_nonneg_right hlog (scaledBox hρ b).volume_pos.le
  rw [add_div, mul_div_right_comm] at hnorm
  change (-C) / V b + (((b.particles / n : ℕ) : ℝ) / V b) * Real.log w ≤ _ at hnorm
  change Real.log w / (n : ℝ) - ε <
    (-C) / V b + (((b.particles / n : ℕ) : ℝ) / V b) * Real.log w at hlocal
  linarith only [hnorm, hlocal]

end
end BoseEinstein
