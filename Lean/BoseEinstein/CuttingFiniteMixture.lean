import BoseEinstein.CuttingCanonicalAsymptotics
import BoseEinstein.CuttingSectorApproximation
import Mathlib.Analysis.Convex.Jensen

/-!
# Cutting mixtures of canonical sectors
-/

namespace BoseEinstein

noncomputable section

/-- Finite cell weights, with each occupied number sector having a positive
Dirichlet partition function. -/
structure CuttingFiniteMixture (L : SideLength) (v : Interaction) (T : Temperature) (w : ℝ) where
  Index : Type
  fintype : Fintype Index
  particles : Index → ℕ
  weight : Index → ℝ
  weight_pos : ∀ i, 0 < weight i
  weight_sum : ∑ i ∈ @Finset.univ Index fintype, weight i = 1
  positive_partition : ∀ i, 0 < cuttingDirichletPartitionFunction ⟨particles i, L⟩ v w T

/-- Mean retained particle number. -/
def CuttingFiniteMixture.mean {L : SideLength} {v : Interaction} {T : Temperature} {w : ℝ}
    (r : CuttingFiniteMixture L v T w) : ℝ :=
  ∑ i ∈ @Finset.univ r.Index r.fintype, r.weight i * (r.particles i : ℝ)

/-- Weighted sum of the fixed-number Dirichlet free energies. -/
def CuttingFiniteMixture.freeEnergy {L : SideLength} {v : Interaction} {T : Temperature} {w : ℝ}
    (r : CuttingFiniteMixture L v T w) : ℝ :=
  ∑ i ∈ @Finset.univ r.Index r.fintype, r.weight i * cuttingDirichletFreeEnergy ⟨r.particles i, L⟩ v w T

set_option maxHeartbeats 1600000 in
/-- Cut the canonical state in every occupied sector of a finite number
mixture. The bounds use the mean number and the averaged canonical cost. -/
theorem exists_cuttingFiniteMixture_of_canonicalSectors :
    ∃ C > (0 : ℝ), ∀ {I : Type} [Fintype I] (L : SideLength) (v : Interaction) (T : Temperature)
      (w penalty : ℝ) (n : I → ℕ) (q : I → ℝ),
      0 < w → 0 ≤ penalty → (∀ i, 0 < q i) → (∑ i, q i) = 1 →
      (∀ i, 0 < interactionPartitionFunction ⟨n i, L⟩ v T) →
      let m := ∑ i, q i * (n i : ℝ)
      ∃ r : CuttingFiniteMixture L v T w,
        0 ≤ m - r.mean ∧ m - r.mean ≤ m * (6 * w / L.val) + 1 ∧
        r.freeEnergy ≤ (∑ i, q i * canonicalFreeEnergy ⟨n i, L⟩ v T) +
          cuttingMixtureSeamCost L T w penalty C m + T.val * Real.log (m + 1) := by
  obtain ⟨C, hC, hCut⟩ := exists_cuttingRetainedTrial_of_canonical
  refine ⟨C, hC, fun {I} _ L v T w penalty n q hw hp hq hQ hZ ↦ ?_⟩
  classical
  let m : ℝ := ∑ i, q i * (n i : ℝ)
  change ∃ r : CuttingFiniteMixture L v T w,
    0 ≤ m - r.mean ∧ m - r.mean ≤ m * (6 * w / L.val) + 1 ∧
    r.freeEnergy ≤ (∑ i, q i * canonicalFreeEnergy ⟨n i, L⟩ v T) +
      cuttingMixtureSeamCost L T w penalty C m + T.val * Real.log (m + 1)
  have hLocal (i : I) := hCut ⟨n i, L⟩ v T w 1 penalty hw zero_lt_one hp (hZ i)
  choose r hLoss₀ hLoss hF using hLocal
  let J (i : I) := {j : Fin (n i + 1) // 0 < (r i).numberWeight j}
  let _ (i : I) : Fintype (J i) := by dsimp only [J]; infer_instance
  let W (x : Σ i, J i) := q x.1 * (r x.1).numberWeight x.2.val
  have hAverage (f : ∀ i, Fin (n i + 1) → ℝ) :
      (∑ x : Σ i, J i, W x * f x.1 x.2.val) =
      ∑ i, q i * ∑ j, (r i).numberWeight j * f i j := by
    rw [Fintype.sum_sigma]
    refine Finset.sum_congr rfl (fun i _ ↦ ?_)
    simp only [W, mul_assoc, ← Finset.mul_sum]
    rw [sum_positive_sectorWeights (r i).numberWeight_nonneg]
  have hpSum : (∑ x : Σ i, J i, W x) = 1 := by
    have hWeight (i : I) : (∑ j : Fin (n i + 1), (r i).numberWeight j) = 1 := (r i).sum_numberWeight
    have h := hAverage (fun _ _ ↦ 1)
    simpa only [mul_one, hWeight, hQ] using h
  let out : CuttingFiniteMixture L v T w :=
    ⟨Σ i, J i, inferInstance, (fun x ↦ x.2.val.val), W, (fun x ↦ mul_pos (hq x.1) x.2.property),
      hpSum, (fun x ↦ (r x.1).dirichletPartition_pos_of_numberWeight_pos T x.2.val x.2.property)⟩
  have hM : out.mean = ∑ i, q i * (r i).meanParticles := by
    unfold CuttingFiniteMixture.mean
    simpa only [out, CuttingRetainedTrial.meanParticles_eq_sum] using hAverage (fun _ j ↦ (j.val : ℝ))
  have hSumLoss : m - out.mean = ∑ i, q i * ((n i : ℝ) - (r i).meanParticles) := by
    rw [hM]
    simp only [m, mul_sub, Finset.sum_sub_distrib]
  have hSumLossBound : (∑ i, q i * ((n i : ℝ) * (6 * w / L.val) + 1)) = m * (6 * w / L.val) + 1 := by
    simp only [mul_add, Finset.sum_add_distrib, ← mul_assoc, ← Finset.sum_mul, mul_one, hQ, m]
  have hEnergy : out.freeEnergy = ∑ i, q i * ∑ j,
      (r i).numberWeight j * cuttingDirichletFreeEnergy ⟨j.val, L⟩ v w T :=
    hAverage (fun _ j ↦ cuttingDirichletFreeEnergy ⟨j.val, L⟩ v w T)
  let α := C / w ^ 2 + T.val * ((6 * w / L.val) * (penalty + Real.log (2 * oneParticleHeatTrace L T)) +
    Real.log (1 + Real.exp (-penalty)))
  let B := T.val * ((penalty + Real.log (2 * oneParticleHeatTrace L T)) + Real.log 2)
  have hAffine (z : ℝ) : cuttingMixtureSeamCost L T w penalty C z = z * α + B := by
    dsimp only [cuttingMixtureSeamCost, α, B]
    ring
  have hSumSeam : (∑ i, q i * cuttingMixtureSeamCost L T w penalty C (n i : ℝ)) =
      cuttingMixtureSeamCost L T w penalty C m := by
    simp only [hAffine, mul_add, Finset.sum_add_distrib, ← mul_assoc, ← Finset.sum_mul, hQ, one_mul, m]
  have hJ := strictConcaveOn_log_Ioi.concaveOn.le_map_sum
    (t := Finset.univ) (w := q) (p := fun i ↦ (n i : ℝ) + 1)
    (fun i _ ↦ (hq i).le) hQ (fun i _ ↦ show 0 < (n i : ℝ) + 1 by positivity)
  have hMeanOne : (∑ i, q i * ((n i : ℝ) + 1)) = m + 1 := by
    simp only [mul_add, Finset.sum_add_distrib, mul_one, hQ, m]
  simp only [smul_eq_mul, hMeanOne] at hJ
  refine ⟨out, ?_, ?_, ?_⟩
  · rw [hSumLoss]
    exact Finset.sum_nonneg (fun i _ ↦ mul_nonneg (hq i).le (hLoss₀ i))
  · rw [hSumLoss, ← hSumLossBound]
    exact Finset.sum_le_sum (fun i _ ↦ mul_le_mul_of_nonneg_left (hLoss i) (hq i).le)
  · rw [hEnergy]
    have hPoint (i : I) :
        (∑ j, (r i).numberWeight j * cuttingDirichletFreeEnergy ⟨j.val, L⟩ v w T) ≤
          canonicalFreeEnergy ⟨n i, L⟩ v T + cuttingMixtureSeamCost L T w penalty C (n i : ℝ) +
            T.val * Real.log ((n i : ℝ) + 1) := by
      have h₁ := (r i).sum_dirichletFreeEnergy_le T
      have h₂ := hF i
      dsimp only [cuttingMixtureSeamCost]
      linarith only [h₁, h₂]
    calc
      _ ≤ ∑ i, q i * (canonicalFreeEnergy ⟨n i, L⟩ v T +
          cuttingMixtureSeamCost L T w penalty C (n i : ℝ) + T.val * Real.log ((n i : ℝ) + 1)) :=
        Finset.sum_le_sum (fun i _ ↦ mul_le_mul_of_nonneg_left (hPoint i) (hq i).le)
      _ = (∑ i, q i * canonicalFreeEnergy ⟨n i, L⟩ v T) + cuttingMixtureSeamCost L T w penalty C m +
          T.val * (∑ i, q i * Real.log ((n i : ℝ) + 1)) := by
        simp only [mul_add, Finset.sum_add_distrib, hSumSeam]
        congr 1
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl (fun i _ ↦ by ring)
      _ ≤ _ := add_le_add le_rfl (mul_le_mul_of_nonneg_left hJ T.property.le)

end
end BoseEinstein
