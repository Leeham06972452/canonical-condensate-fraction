import BoseEinstein.ConfinementGrid
import BoseEinstein.PartitionBounds
import BoseEinstein.PartitionLowerTrace

/-!
# Thermal-volume lower bound for the interacting partition function

The identity-permutation term is bounded below by a sum over choices
of separated cubes and thermal subcubes. Their cardinality cancels the
length introduced for the separation of the cubes.
-/

namespace BoseEinstein

open Filter
open scoped ENNReal Topology

noncomputable section

/-- A universal constant in the canonical confinement bound. -/
def confinementLowerConstant : ℝ :=
  confinedCellMass.toReal / 2

theorem confinementLowerConstant_pos : 0 < confinementLowerConstant :=
  div_pos (ENNReal.toReal_pos confinedCellMass_pos.ne' confinedCellMass_ne_top) (by norm_num)

private theorem cast_descFactorial_ge_half_pow {m n : ℕ} (h : 2*n ≤ m) :
    ((m : ℝ) / 2)^n ≤ (m.descFactorial n : ℝ) := by
  have hN : (2 : ℝ) * n ≤ m := by exact_mod_cast h
  have hC : ((m : ℝ) / 2) ≤ ((m + 1 - n : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]
    linarith
  exact (pow_le_pow_left₀ (by positivity) hC _).trans
    (by exact_mod_cast Nat.pow_sub_le_descFactorial m n)

/-- The trace estimate in terms of the number of cells per Cartesian side. -/
theorem interactionPartitionFunction_ge_confinementGrid (b : Box) (v : Interaction) (T : Temperature)
    {m q : ℕ} (hm : 0 < m) {d : ℝ} (hd : confinementRange v < d) (hstep : 2*d ≤ b.side.val / m)
    (hq : (q : ℝ) * confinementWidth (T.val⁻¹ / 2) ≤ d) (hN : 2*b.particles ≤ m^3) :
    (confinementLowerConstant * ((m : ℝ) * (q : ℝ))^3)^b.particles /
      (b.particles.factorial : ℝ) ≤ interactionPartitionFunction b v T := by
  classical
  let t := T.val⁻¹ / 2
  let C := confinedCellMass.toReal
  have ht : 0 < t := div_pos (inv_pos.mpr T.property) (by positivity)
  have hd0 := (confinementRange_pos v).trans hd
  have hz : 0 ≤ interactionPartitionFunction b v T := by
    cases v <;> exact tsum_nonneg (fun i ↦ (boltzmannWeight_pos _ T i).le)
  let p := partitionFunction_ge_confinedPlacements b v T
    (confinementPlacementCenters b t (m := m) (q := q))
    (confinementPlacementCenters_interior b ht hm hd0 hstep hq)
    (confinementPlacementCenters_separated b v ht hm hd hstep hq)
    (confinementPlacement_pairwise_disjoint_left b ht (le_trans (by linarith) hstep) hq)
  have hp :
      ((m^3).descFactorial b.particles : ℝ) * (((q:ℝ)^3)^b.particles) * C^b.particles /
        (b.particles.factorial : ℝ) ≤ interactionPartitionFunction b v T := by
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top p
    simpa only [card_confinementPlacement, ENNReal.toReal_ofReal hz, ENNReal.toReal_div,
      ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_pow, Nat.cast_mul, Nat.cast_pow, C] using h
  have hdesc : (((m : ℝ)^3) / 2)^b.particles ≤ ((m^3).descFactorial b.particles : ℝ) := by
    simpa only [Nat.cast_pow] using cast_descFactorial_ge_half_pow hN
  refine le_trans ?_ hp
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  rw [confinementLowerConstant, mul_pow (m : ℝ) (q : ℝ),
    show confinedCellMass.toReal / 2 * ((m : ℝ) ^ 3 * (q : ℝ) ^ 3) =
      (m : ℝ)^3 / 2 * (q : ℝ)^3 * C by dsimp only [C]; ring, mul_pow, mul_pow]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hdesc (by positivity))
    (pow_nonneg ENNReal.toReal_nonneg _)

private theorem floor_ge_half {x : ℝ} (hx : 1 ≤ x) : x / 2 ≤ (⌊x⌋₊ : ℝ) := by
  have h := Nat.lt_floor_add_one x
  by_cases hx2 : 2 ≤ x
  · linarith
  · have hf : (1 : ℝ) ≤ (⌊x⌋₊ : ℝ) := by
      exact_mod_cast Nat.le_floor (by simpa using hx : ((1 : ℕ) : ℝ) ≤ x)
    linarith

private theorem thermalSide_le_of_width (b : Box) (T : Temperature) :
    thermalSide b T ≤ b.side.val / (6 * confinementWidth (T.val⁻¹ / 2)) := by
  unfold confinementWidth thermalSide
  rw [show 2 * (T.val⁻¹ / 2) = T.val⁻¹ by ring, Real.sqrt_inv]
  have hT := Real.sqrt_pos.mpr T.property
  have hP : 1 ≤ Real.sqrt Real.pi := by
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt (show 1 ≤ Real.pi from by linarith [Real.pi_gt_three])
  have hEq : b.side.val / (6 * ((Real.sqrt T.val)⁻¹ / 100)) =
      (100 / 6) * (b.side.val * Real.sqrt T.val) := by
    field_simp [hT.ne']
  rw [hEq]
  exact (div_le_self (mul_nonneg b.side.property.le hT.le) (by linarith)).trans
    (le_mul_of_one_le_left (mul_nonneg b.side.property.le hT.le) (by norm_num))

/-- Section 2's lower bound in thermal-volume units. The spacing and density
conditions allow a positive fraction of the large cubes to remain vacant. -/
theorem interactionPartitionFunction_ge_thermalVolume (b : Box) (v : Interaction) (T : Temperature)
    {d : ℝ} (hd : confinementRange v < d) (hw : confinementWidth (T.val⁻¹ / 2) ≤ d)
    (hSide : 6 * d ≤ b.side.val) (hDensity : 54 * d^3 * b.density ≤ 1) :
    (confinementLowerConstant * thermalVolume b T)^b.particles /
      (b.particles.factorial : ℝ) ≤ interactionPartitionFunction b v T := by
  let s := confinementWidth (T.val⁻¹ / 2)
  let m : ℕ := ⌊b.side.val / (2*d)⌋₊
  let q : ℕ := ⌊d/s⌋₊
  have hs : 0 < s := confinementWidth_pos (div_pos (inv_pos.mpr T.property) (by positivity))
  have hd0 := (confinementRange_pos v).trans hd
  have hm0 : 3 ≤ b.side.val / (2*d) :=
    (le_div_iff₀ (by positivity : 0 < 2*d)).mpr (by linarith)
  have hm : b.side.val / (3*d) ≤ (m : ℝ) := by
    have hf := Nat.lt_floor_add_one (b.side.val / (2*d))
    change b.side.val / (2*d) < (m : ℝ) + 1 at hf
    have he : b.side.val / (3*d) = (2/3) * (b.side.val / (2*d)) := by
      field_simp [hd0.ne']
    rw [he]
    linarith
  have hmPos : 0 < m := Nat.cast_pos.mp (by
    exact lt_of_lt_of_le (div_pos b.side.property (show 0<3*d by positivity)) hm)
  have hspace : 2*d ≤ b.side.val / (m : ℝ) := by
    have h : (m : ℝ) ≤ b.side.val / (2*d) :=
      Nat.floor_le (div_nonneg b.side.property.le (by positivity))
    have h' := (le_div_iff₀ (show 0<2*d by positivity)).mp h
    exact (le_div_iff₀ (Nat.cast_pos.mpr hmPos)).mpr (by rwa [mul_comm])
  have hq : d / (2*s) ≤ (q : ℝ) := by
    have he : d / (2*s) = (d/s)/2 := by field_simp [hs.ne']
    rw [he]
    exact floor_ge_half ((le_div_iff₀ hs).mpr (by simpa only [one_mul] using hw))
  have hqFit : (q : ℝ) * s ≤ d :=
    (le_div_iff₀ hs).mp (Nat.floor_le (div_nonneg hd0.le hs.le))
  have hNP : 2*b.particles ≤ m^3 := by
    have hC : (2 : ℝ) * (b.particles : ℝ) ≤ (b.side.val / (3*d))^3 := by
      rw [Box.density, ← mul_div_assoc] at hDensity
      have hDensity' := (div_le_iff₀ b.volume_pos).mp hDensity
      rw [Box.volume] at hDensity'
      rw [div_pow, show (3*d)^3 = 27*d^3 by ring]
      apply (le_div_iff₀ (by positivity : 0 < 27*d^3)).mpr
      convert hDensity' using 1 <;> ring
    exact_mod_cast hC.trans (pow_le_pow_left₀ (div_nonneg b.side.property.le (by positivity)) hm 3)
  have hMQ : thermalSide b T ≤ (m : ℝ) * (q : ℝ) :=
    (thermalSide_le_of_width b T).trans (calc
      b.side.val / (6*s) = b.side.val / (3*d) * (d / (2*s)) := by
        field_simp [hd0.ne', hs.ne']
        ring
      _ ≤ _ := mul_le_mul hm hq (by positivity) (Nat.cast_nonneg _))
  have hBound := interactionPartitionFunction_ge_confinementGrid b v T hmPos hd hspace hqFit hNP
  refine (div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)).trans hBound
  apply pow_le_pow_left₀ (mul_nonneg confinementLowerConstant_pos.le
    (pow_nonneg (thermalSide_pos b T).le _))
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (thermalSide_pos b T).le hMQ _)
    confinementLowerConstant_pos.le

/-- At fixed parameters the confinement estimate holds throughout the
thermodynamic filter whenever the packing density has a strict margin. -/
theorem eventually_interactionPartitionFunction_ge_thermalVolume (v : Interaction) (T : Temperature)
    {ρ d : ℝ} (hd : confinementRange v < d)
    (hw : confinementWidth (T.val⁻¹ / 2) ≤ d) (hpack : 54 * d^3 * ρ < 1) :
    ∀ᶠ b in thermodynamic ρ,
      (confinementLowerConstant * thermalVolume b T)^b.particles /
        (b.particles.factorial : ℝ) ≤ interactionPartitionFunction b v T := by
  have hd0 := (confinementRange_pos v).trans hd
  have hC : 0 < 54*d^3 := by positivity
  have hD : ρ < (54*d^3)⁻¹ := by
    rw [← one_div]
    exact (lt_div_iff₀ hC).mpr (by simpa only [mul_comm ρ] using hpack)
  filter_upwards [tendsto_atTop.mp (tendsto_side_thermodynamic ρ) (6*d),
    (tendsto_order.mp (tendsto_density_thermodynamic ρ)).2 _ hD] with b hL hρb
  have h' : b.density * (54*d^3) < 1 := (lt_div_iff₀ hC).mp (by simpa only [one_div] using hρb)
  exact interactionPartitionFunction_ge_thermalVolume b v T hd hw hL (by simpa only [mul_comm b.density] using h'.le)

end
end BoseEinstein
