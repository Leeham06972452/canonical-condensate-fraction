import BoseEinstein.ScatteringTrialPositionTruncation
import BoseEinstein.LocalExchangeEntropy

/-!
# Full Weyl-column mass and reference kinetic summability

Parseval across particle sectors preserves the Gibbs weight of every
Weyl-displaced column. The kinetic energy carried by the excited label
is summable against the Gibbs weights by a half-temperature comparison.
-/

namespace BoseEinstein

open MeasureTheory Filter
open scoped ENNReal

noncomputable section

variable (L : SideLength) (β m D : ℝ)

/-- The physical number sectors account for the entire Gibbs weight of
each displaced reference column. -/
theorem weylScatteringReferenceColumn_normSq_hasSum (i : ℕ × ExcitedOccupation) :
    HasSum (fun n ↦ ‖weylScatteringReferenceColumn L β m D n i‖ ^ 2)
      (displacedThermalWeight L β m i) := by
  let B := displacedThermalEigenbasis (oneModeWeyl (constantOrbitalDisplacement L D))
  let q := displacedThermalWeight L β m i
  have h := displacedOccupationSectorProjection_norm_sq_hasSum L (B i)
  rw [B.orthonormal.norm_eq_one i, one_pow] at h
  have h' := h.mul_left q
  rw [mul_one] at h'
  refine h'.congr_fun fun n ↦ ?_
  rw [weylScatteringReferenceColumn, norm_smul, mul_pow, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (displacedThermalWeight_pos L β m i).le]

set_option maxHeartbeats 850000 in
/-- Parseval and the normalization of the massive ideal weights give
total unfiltered reference mass one on the joint column index. -/
theorem weylScatteringReferenceColumns_totalNormSq_hasSum (hβ : 0 < β) (hm : 0 < m) :
    HasSum (fun p : ℕ × (ℕ × ExcitedOccupation) ↦ ‖weylScatteringReferenceColumn L β m D p.1 p.2‖ ^ 2) 1 := by
  let F (p : (ℕ × ExcitedOccupation) × ℕ) := ‖weylScatteringReferenceColumn L β m D p.2 p.1‖ ^ 2
  have hRow (i : ℕ × ExcitedOccupation) : HasSum (fun n ↦ F (i, n)) (displacedThermalWeight L β m i) :=
    weylScatteringReferenceColumn_normSq_hasSum L β m D i
  have hOuter := displacedThermalWeight_hasSum L hβ hm
  have hSum : Summable F := (summable_prod_of_nonneg (fun _ ↦ sq_nonneg _)).2
    ⟨fun i ↦ (hRow i).summable, hOuter.summable.congr (fun i ↦ (hRow i).tsum_eq.symm)⟩
  have hF : HasSum F 1 := ((hSum.hasSum.prod_fiberwise hRow).unique hOuter) ▸ hSum.hasSum
  exact (Equiv.prodComm ℕ (ℕ × ExcitedOccupation)).hasSum_iff.2 hF

private def thermalOccupationAction (L : SideLength) (m : ℝ) (i : ℕ × ExcitedOccupation) : ℝ :=
  let a := (grandOccupationZeroModeEquiv.symm i).2
  ∑ k ∈ a.counts.support, (a.counts k : ℝ) * (rescaledKineticCoefficient * momentumNorm L k ^ 2 + m)

private theorem thermalOccupationAction_kinetic_le (L : SideLength) {m : ℝ} (hm : 0 ≤ m)
    (i : ℕ × ExcitedOccupation) :
    rescaledKineticCoefficient * excitedOccupationKineticEnergy L i.2 ≤ thermalOccupationAction L m i := by
  let a := (grandOccupationZeroModeEquiv.symm i).2
  rw [← occupationKineticEnergy_zeroModeEquiv L i, occupationKineticEnergy_eq_sum, Finset.mul_sum]
  refine Finset.sum_le_sum (fun k _ ↦ ?_)
  have h := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (a := rescaledKineticCoefficient * momentumNorm L k ^ 2) hm)
    (Nat.cast_nonneg (α := ℝ) (a.counts k))
  simpa only [a, mul_left_comm] using h

private theorem displacedThermalWeight_eq_action (L : SideLength) (β m : ℝ) (i : ℕ × ExcitedOccupation) :
    displacedThermalWeight L β m i = Real.exp (-massiveIdealLogPartition L β m - β * thermalOccupationAction L m i) := by
  simp only [displacedThermalWeight, thermalOccupationAction, idealModeGap]
  rw [Finset.mul_sum]
  apply congrArg Real.exp
  apply congrArg (fun x ↦ -massiveIdealLogPartition L β m - x)
  exact Finset.sum_congr rfl (fun k _ ↦ by ring)

/-- The entire excited-label kinetic mean is finite, uniformly in the
Weyl displacement parameter. -/
theorem summable_displacedThermalWeight_kinetic (L : SideLength) {β m : ℝ} (hβ : 0 < β) (hm : 0 < m) :
    Summable (fun i ↦ displacedThermalWeight L β m i * excitedOccupationKineticEnergy L i.2) := by
  let β' := β / 2
  let c := rescaledKineticCoefficient
  let A := Real.exp (massiveIdealLogPartition L β' m - massiveIdealLogPartition L β m) / (β' * c)
  have hβ' : 0 < β' := half_pos hβ
  have hPos : 0 < β' * c := mul_pos hβ' rescaledKineticCoefficient_pos
  refine ((displacedThermalWeight_hasSum L hβ' hm).summable.mul_left A).of_nonneg_of_le
    (fun i ↦ mul_nonneg (displacedThermalWeight_pos L β m i).le (excitedOccupationKineticEnergy_nonneg L i.2)) ?_
  intro i
  let K := excitedOccupationKineticEnergy L i.2
  let E := thermalOccupationAction L m i
  have hKE : c * K ≤ E := thermalOccupationAction_kinetic_le L hm.le i
  have hExp : K ≤ Real.exp (β' * E) / (β' * c) := by
    apply (le_div_iff₀ hPos).2
    calc
      K * (β' * c) = β' * (c * K) := by ring
      _ ≤ β' * E := mul_le_mul_of_nonneg_left hKE hβ'.le
      _ ≤ _ := (le_add_of_nonneg_right (by norm_num : (0 : ℝ) ≤ 1)).trans (Real.add_one_le_exp _)
  rw [displacedThermalWeight_eq_action L β m i, displacedThermalWeight_eq_action L β' m i]
  change Real.exp (-massiveIdealLogPartition L β m - β * E) * K ≤ A *
    Real.exp (-massiveIdealLogPartition L β' m - β' * E)
  calc
    _ ≤ Real.exp (-massiveIdealLogPartition L β m - β * E) * (Real.exp (β' * E) / (β' * c)) :=
      mul_le_mul_of_nonneg_left hExp (Real.exp_nonneg _)
    _ = Real.exp ((-massiveIdealLogPartition L β m - β * E) + β' * E) / (β' * c) := by
      rw [Real.exp_add, mul_div_assoc]
    _ = Real.exp ((massiveIdealLogPartition L β' m - massiveIdealLogPartition L β m) +
        (-massiveIdealLogPartition L β' m - β' * E)) / (β' * c) := by
      congr 2
      dsimp only [β']
      ring
    _ = _ := by
      change _ = (Real.exp (massiveIdealLogPartition L β' m - massiveIdealLogPartition L β m) / (β' * c)) *
        Real.exp (-massiveIdealLogPartition L β' m - β' * E)
      rw [Real.exp_add]
      ring

private theorem summable_weightedNormSq {I : Type*} (K q : I → ℝ) (W : ℕ × I → ℝ)
    (hK : ∀ i, 0 ≤ K i) (hW : ∀ p, 0 ≤ W p)
    (hRow : ∀ i, HasSum (fun n ↦ W (n, i)) (q i))
    (hOuter : Summable (fun i ↦ q i * K i)) :
    Summable (fun p ↦ K p.2 * W p) := by
  let F (p : I × ℕ) := K p.1 * W (p.2, p.1)
  have h (i : I) : HasSum (fun n ↦ F (i, n)) (q i * K i) := by
    rw [mul_comm]
    exact (hRow i).mul_left (K i)
  have hF : Summable F := (summable_prod_of_nonneg (fun p ↦ mul_nonneg (hK p.1) (hW _))).2
    ⟨fun i ↦ (h i).summable, hOuter.congr (fun i ↦ (h i).tsum_eq.symm)⟩
  exact (Equiv.prodComm ℕ I).summable_iff.2 hF

set_option maxHeartbeats 850000 in
/-- Summing the original excited kinetic eigenvalue against the joint
number-sector and thermal-label reference column mass is finite. -/
theorem summable_weylScatteringReferenceColumns_kinetic (L : SideLength) {β m : ℝ}
    (hβ : 0 < β) (hm : 0 < m) (D : ℝ) :
    Summable (fun p : ℕ × (ℕ × ExcitedOccupation) ↦
      excitedOccupationKineticEnergy L p.2.2 * ‖weylScatteringReferenceColumn L β m D p.1 p.2‖ ^ 2) := by
  exact summable_weightedNormSq
    (fun i ↦ excitedOccupationKineticEnergy L i.2) (displacedThermalWeight L β m)
    (fun p ↦ ‖weylScatteringReferenceColumn L β m D p.1 p.2‖ ^ 2)
    (fun i ↦ excitedOccupationKineticEnergy_nonneg L i.2) (fun _ ↦ sq_nonneg _)
    (weylScatteringReferenceColumn_normSq_hasSum L β m D) (summable_displacedThermalWeight_kinetic L hβ hm)

end
end BoseEinstein
