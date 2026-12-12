import BoseEinstein.IdealAnnulusPhysicalCellProduct
import BoseEinstein.IdealAnnulusPlacedCell

/-!
# Partition bounds from packed Dirichlet occupations

Each packed cell contributes the finite sum of its admissible Dirichlet
occupations after the two cutoffs. The local Boltzmann factors use the
scaled inverse temperature.
-/

namespace BoseEinstein

open Filter MeasureTheory Set
open scoped BigOperators Topology

noncomputable section

local notation "smoothOrder" => ((⊤ : ℕ∞) : WithTop ℕ∞)

theorem interactionPartitionFunction_ge_of_dirichletGrid {α : Type*} [Fintype α]
    {P : α → ℕ} {Ω : α → Type*} [∀ j, Fintype (Ω j)]
    (b : Box) (v : Interaction) (T : Temperature) (S : SideLength) {ρ : ℝ} (hρ : 0 < ρ)
    (labels : Fin b.particles ≃ Σ j, Fin (P j)) {m : ℕ} (hm : 0 < m)
    (q : α ↪ (Fin 3 → Fin m)) (hGrid : confinementRange v + densityLength ρ * S.val < b.side.val / (m : ℝ))
    (hWidth : densityLength ρ * S.val ≤ b.side.val / 2)
    (n : ∀ j, Ω j → Occupation (P j)) (hInj : ∀ j, Function.Injective (n j))
    (hn : ∀ j a, ∀ k ∈ (n j a).counts.support, ∀ i, 0 < k i)
    (ε : α → ℝ) (hε : ∀ j, 0 < ε j) {r : ℝ} (hr : 0 < r)
    (hSep : confinementRange v < densityLength ρ * r)
    (hNorm : ∀ j a, 0 < cellWaveSquaredNorm (separatedDirichletOccupation S (n j a) (ε j) r)) :
    (∏ j, ∑ a : Ω j, dirichletTrialWeight (scaledInverseTemperature ρ T)
      (cellWaveSquaredNorm (separatedDirichletOccupation S (n j a) (ε j) r))
      (cellWaveKineticEnergy (separatedDirichletOccupation S (n j a) (ε j) r))) ≤
      interactionPartitionFunction b v T := by
  classical
  let d := densityLength ρ
  let w := d * S.val
  let C (j : α) := dirichletGridCell b.side m w (q j)
  let c0 (j : α) : Fin (P j) → Fin 3 → ℝ := fun _ ↦ dirichletGridCorner b.side m w (q j)
  let B (j : α) := Module.finrank ℝ (Fin (P j) → Fin 3 → ℝ)
  let f (j : α) (a : Ω j) := separatedDirichletOccupation S (n j a) (ε j) r
  let F (j : α) (a : Ω j) := rescaleCellWave (c0 j) d (B j) (f j a)
  let G (j : α) (a : Ω j) := rescaleCellWave (c0 j) d (B j) (rawDirichletOccupation S (n j a))
  let θ (j : α) (X : Fin (P j) → Fin 3 → ℝ) := d⁻¹ • (X - c0 j)
  let c (j : α) (X : Fin (P j) → Fin 3 → ℝ) :=
    separationCutoff r (θ j X) * dirichletConfigurationCollar S (ε j) (θ j X)
  have hd : 0 < d := densityLength_pos hρ
  have hθ (j : α) : ContDiff ℝ smoothOrder (θ j) := by
    unfold θ
    fun_prop
  have hLocal (j : α) (a : Ω j) : ContDiff ℝ smoothOrder (f j a) :=
    contDiff_separatedDirichletOccupation S (n j a) (ε j) r
  have hFs (j : α) (a : Ω j) : ContDiff ℝ smoothOrder (F j a) := contDiff_rescaleCellWave _ _ _ (hLocal j a)
  have hCs (j : α) : IsClosed (C j) := isClosed_dirichletGridCell b.side m w (q j)
  have hCross (i j : α) (hij : i ≠ j) (x : Fin 3 → ℝ) (hx : x ∈ C i)
      (y : Fin 3 → ℝ) (hy : y ∈ C j) :
      confinementRange v < torusDistance b.side (fun k ↦ (x k : AddCircle b.side.val))
        (fun k ↦ (y k : AddCircle b.side.val)) :=
    dirichletGridCell_separated b.side hm hGrid (q.injective.ne hij) hx hy
  have hDis : Pairwise (fun i j ↦ Disjoint (C i) (C j)) := by
    intro i j hij
    refine disjoint_left.2 fun x hx hy ↦ ?_
    have h := hCross i j hij x hx x hy
    unfold torusDistance at h
    simp only [dist_self, zero_pow (by decide : (2 : ℕ) ≠ 0), Finset.sum_const_zero, Real.sqrt_zero] at h
    exact (lt_asymm (confinementRange_pos v) h)
  have hChart (j : α) (x : Fin 3 → ℝ) (hx : x ∈ C j) (k : Fin 3) :
      0 < x k ∧ x k < b.side.val :=
    dirichletGridCell_coordinate_interior b.side hm
      ((lt_add_of_pos_left w (confinementRange_pos v)).trans hGrid) hx k
  have hGL (j : α) (a : Ω j) : Function.support (G j a) ⊆ univ.pi (fun _ ↦ C j) :=
    support_rescaleRawDirichletOccupation b.side S m (q j) hd (n j a)
  have hGB (j : α) (a : Ω j) : ∃ M : ℝ, ∀ X, ‖G j a X‖ ≤ M := by
    obtain ⟨M, hM⟩ := exists_bound_rawDirichletOccupation S (n j a)
    refine ⟨‖(Real.sqrt (d ^ B j))⁻¹‖ * M, fun X ↦ ?_⟩
    change ‖(Real.sqrt (d ^ B j))⁻¹ * rawDirichletOccupation S (n j a) (θ j X)‖ ≤ _
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hM _) (norm_nonneg _)
  have hGO (j : α) (a a' : Ω j) : (∫ X, G j a X * G j a' X) = if a = a' then 1 else 0 := by
    have hInt := integral_rescaleCellWave_mul (c0 j) hd
      (rawDirichletOccupation S (n j a)) (rawDirichletOccupation S (n j a'))
    change (∫ X, G j a X * G j a' X) = _ at hInt
    rw [hInt, integral_rawDirichletOccupation_mul S (hn j a) (hn j a')]
    rw [(hInj j).eq_iff]
  have hCF (j : α) (a : Ω j) (X : Fin (P j) → Fin 3 → ℝ) : F j a X = c j X * G j a X := by
    change (Real.sqrt (d ^ B j))⁻¹ * f j a (θ j X) =
      c j X * ((Real.sqrt (d ^ B j))⁻¹ * rawDirichletOccupation S (n j a) (θ j X))
    rw [show f j a (θ j X) = c j X * rawDirichletOccupation S (n j a) (θ j X) from
      separatedDirichletOccupation_eq_commonCutoff S (n j a) (hε j) r (θ j X)]
    ring
  have hCn (j : α) (X : Fin (P j) → Fin 3 → ℝ) : c j X ∈ Icc (0 : ℝ) 1 :=
    ⟨mul_nonneg (separationCutoff_nonneg r _) (dirichletConfigurationCollar_nonneg S (ε j) _),
      (mul_le_of_le_one_left (dirichletConfigurationCollar_nonneg S (ε j) _) (separationCutoff_le_one r _)).trans
        (dirichletConfigurationCollar_le_one S (ε j) _)⟩
  have hN (j : α) (a : Ω j) : 0 < ∫ X, F j a X ^ 2 := by
    change 0 < ∫ X, rescaleCellWave (c0 j) d (B j) (f j a) X ^ 2
    rw [integral_rescaleCellWave_sq _ hd]
    exact hNorm j a
  have hTrace := interactionPartitionFunction_ge_of_cellFamilies b v T labels C hCs hDis hChart hCross F G hFs
    (fun j a ↦ rescaleCellWave_permute _ _ (separatedDirichletOccupation_permute S (n j a) (ε j) r)) hGL
    (fun j a X hX _ _ hij ↦ separation_lt_of_mem_tsupport_placedDirichletOccupation b.side S m (q j)
      hd (hε j) hr hSep hWidth (n j a) hX hij)
    (fun j a ↦ measurable_const.mul ((measurable_rawDirichletOccupation S (n j a)).comp (hθ j).continuous.measurable))
    hGB hGO c
    (fun j ↦ ((separationCutoff_contDiff r).continuous.measurable.comp (hθ j).continuous.measurable).mul
      ((contDiff_dirichletConfigurationCollar S (ε j)).continuous.measurable.comp (hθ j).continuous.measurable))
    hCn hCF hN
  have hWeight (j : α) (a : Ω j) : trialBoltzmannWeight T
      (∫ X, F j a X ^ 2) (∑ p : Fin (P j) × Fin 3,
        ∫ X, fderiv ℝ (F j a) X (@cellDirection _ (Classical.decEq _) p) ^ 2) =
        dirichletTrialWeight (scaledInverseTemperature ρ T) (cellWaveSquaredNorm (f j a)) (cellWaveKineticEnergy (f j a)) := by
    have heq (p : Fin (P j) × Fin 3) : @cellDirection _ (Classical.decEq _) p = cellDirection p :=
      congrArg (fun h : DecidableEq (Fin (P j)) ↦ @cellDirection _ h p) (Subsingleton.elim _ _)
    simp_rw [heq]
    exact trialBoltzmannWeight_rescaleCellWave ρ hρ T (c0 j) ((hLocal j a).differentiable (by simp))
  simp_rw [hWeight] at hTrace
  exact hTrace

end
end BoseEinstein
