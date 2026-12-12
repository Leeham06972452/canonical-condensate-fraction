import BoseEinstein.IdealAnnulusCellDilation
import BoseEinstein.IdealAnnulusOccupationWeightLimit
import BoseEinstein.IdealAnnulusSmoothTrials

/-!
# Dirichlet trials placed in physical grid cells

The translating dilation sends a fixed rescaled cell to a physical grid
cell. The original reference waves remain orthonormal and the cutoffs
leave the smooth physical waves supported on separated configurations.
-/

namespace BoseEinstein

open MeasureTheory Set
open scoped BigOperators

noncomputable section

local notation "smoothOrder" => ((⊤ : ℕ∞) : WithTop ℕ∞)

/-- The ideal occupation on the open Dirichlet cell, extended by zero. -/
def rawDirichletOccupation (L : SideLength) {N : ℕ} (n : Occupation N) :
    (Fin N → Fin 3 → ℝ) → ℝ :=
  (dirichletConfigurationCell L N).indicator (dirichletOccupationWave L n)

theorem measurable_rawDirichletOccupation (L : SideLength) {N : ℕ} (n : Occupation N) :
    Measurable (rawDirichletOccupation L n) :=
  (contDiff_dirichletOccupationWave L n).continuous.measurable.indicator (measurableSet_dirichletConfigurationCell L N)

theorem exists_bound_rawDirichletOccupation (L : SideLength) {N : ℕ} (n : Occupation N) :
    ∃ M : ℝ, ∀ X, ‖rawDirichletOccupation L n X‖ ≤ M := by
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : Fin N → Fin 3 → ℝ) L.val).exists_bound_of_continuousOn
    (contDiff_dirichletOccupationWave L n).continuous.continuousOn
  refine ⟨max 0 M, fun X ↦ ?_⟩
  by_cases hX : X ∈ dirichletConfigurationCell L N
  · rw [rawDirichletOccupation, indicator_of_mem hX]
    exact (hM X (dirichletConfigurationCell_subset_closedBall L N hX)).trans (le_max_right _ _)
  · rw [rawDirichletOccupation, indicator_of_notMem hX, norm_zero]
    exact le_max_left _ _

open Classical in
theorem integral_rawDirichletOccupation_mul (L : SideLength) {N : ℕ} {n m : Occupation N}
    (hn : ∀ k ∈ n.counts.support, ∀ j, 0 < k j) (hm : ∀ k ∈ m.counts.support, ∀ j, 0 < k j) :
    (∫ X, rawDirichletOccupation L n X * rawDirichletOccupation L m X) = if n = m then 1 else 0 := by
  have h (X : Fin N → Fin 3 → ℝ) :
      rawDirichletOccupation L n X * rawDirichletOccupation L m X =
        (dirichletConfigurationCell L N).indicator (fun Y ↦ dirichletOccupationWave L n Y *
          dirichletOccupationWave L m Y) X := by
    by_cases hx : X ∈ dirichletConfigurationCell L N
    · simp only [rawDirichletOccupation, indicator_of_mem hx]
    · simp only [rawDirichletOccupation, indicator_of_notMem hx, zero_mul]
  simp_rw [h]
  rw [integral_indicator (measurableSet_dirichletConfigurationCell L N)]
  exact integral_dirichletOccupationWave_mul L hn hm

/-- The lower Cartesian corner of a closed physical grid cell. -/
def dirichletGridCorner (L : SideLength) (m : ℕ) (w : ℝ) (q : Fin 3 → Fin m) : Fin 3 → ℝ :=
  fun k ↦ dirichletGridCenter L m q k - w / 2

theorem isClosed_dirichletGridCell (L : SideLength) (m : ℕ) (w : ℝ) (q : Fin 3 → Fin m) :
    IsClosed (dirichletGridCell L m w q) := by
  show IsClosed {x : Fin 3 → ℝ | ∀ k, |x k - dirichletGridCenter L m q k| ≤ w / 2}
  rw [show {x : Fin 3 → ℝ | ∀ k, |x k - dirichletGridCenter L m q k| ≤ w / 2} =
    ⋂ k, {x | |x k - dirichletGridCenter L m q k| ≤ w / 2} by ext; simp]
  exact isClosed_iInter fun k ↦ isClosed_le (((continuous_apply k).sub continuous_const).abs) continuous_const

private theorem mem_gridCell_of_mem_rescaled_dirichletConfigurationCell (L S : SideLength)
    (m : ℕ) (q : Fin 3 → Fin m) {d : ℝ} (hd : 0 < d) {N : ℕ} {X : Fin N → Fin 3 → ℝ}
    (hX : d⁻¹ • (X - fun _ ↦ dirichletGridCorner L m (d * S.val) q) ∈ dirichletConfigurationCell S N)
    (i : Fin N) : X i ∈ dirichletGridCell L m (d * S.val) q := by
  intro k
  have h := (mem_univ_pi.1 (mem_univ_pi.1 hX i)) k
  change d⁻¹ * (X i k - (dirichletGridCenter L m q k - (d * S.val) / 2)) ∈ Ioo 0 S.val at h
  have hleft : 0 < X i k - (dirichletGridCenter L m q k - (d * S.val) / 2) :=
    pos_of_mul_pos_right h.1 (inv_nonneg.2 hd.le)
  have hright : X i k - (dirichletGridCenter L m q k - (d * S.val) / 2) < d * S.val := by
    have hh := mul_lt_mul_of_pos_left h.2 hd
    rwa [← mul_assoc, mul_inv_cancel₀ hd.ne', one_mul] at hh
  exact abs_le.2 ⟨by linarith, by linarith⟩

theorem support_rescaleRawDirichletOccupation (L S : SideLength) (m : ℕ) (q : Fin 3 → Fin m)
    {d : ℝ} (hd : 0 < d) {N : ℕ} (n : Occupation N) :
    Function.support (rescaleCellWave (fun _ ↦ dirichletGridCorner L m (d * S.val) q) d
      (Module.finrank ℝ (Fin N → Fin 3 → ℝ)) (rawDirichletOccupation S n)) ⊆
      univ.pi (fun _ ↦ dirichletGridCell L m (d * S.val) q) := by
  intro X hX
  let Y : Fin N → Fin 3 → ℝ := d⁻¹ • (X - fun _ ↦ dirichletGridCorner L m (d * S.val) q)
  have hY : Y ∈ dirichletConfigurationCell S N := by
    by_contra hNot
    exact hX (by
      change (Real.sqrt (d ^ Module.finrank ℝ (Fin N → Fin 3 → ℝ)))⁻¹ * rawDirichletOccupation S n Y = 0
      rw [rawDirichletOccupation, indicator_of_notMem hNot, mul_zero])
  exact mem_univ_pi.2 (mem_gridCell_of_mem_rescaled_dirichletConfigurationCell L S m q hd hY)

theorem tsupport_rescaleCellWave_subset {N : ℕ} (a : Fin N → Fin 3 → ℝ) (d : ℝ)
    (F : (Fin N → Fin 3 → ℝ) → ℝ) :
    tsupport (rescaleCellWave a d (Module.finrank ℝ (Fin N → Fin 3 → ℝ)) F) ⊆
      (fun X ↦ d⁻¹ • (X - a)) ⁻¹' tsupport F := by
  have hc : Continuous (fun X : Fin N → Fin 3 → ℝ ↦ d⁻¹ • (X - a)) := by fun_prop
  refine closure_minimal ?_ ((isClosed_tsupport F).preimage hc)
  intro X hX
  by_contra h
  have h' : d⁻¹ • (X - a) ∉ tsupport F := h
  exact hX (by
    change (Real.sqrt (d ^ Module.finrank ℝ (Fin N → Fin 3 → ℝ)))⁻¹ * F (d⁻¹ • (X - a)) = 0
    rw [image_eq_zero_of_notMem_tsupport h', mul_zero])

theorem separatedDirichletOccupation_eq_commonCutoff (S : SideLength) {N : ℕ} (n : Occupation N)
    {ε : ℝ} (hε : 0 < ε) (r : ℝ) (Y : Fin N → Fin 3 → ℝ) :
    separatedDirichletOccupation S n ε r Y =
      (separationCutoff r Y * dirichletConfigurationCollar S ε Y) * rawDirichletOccupation S n Y := by
  by_cases hY : Y ∈ dirichletConfigurationCell S N
  · simp only [rawDirichletOccupation, indicator_of_mem hY, separatedDirichletOccupation,
      collaredDirichletOccupation, mul_assoc]
  · have hz := image_eq_zero_of_notMem_tsupport (fun h ↦ hY (tsupport_separatedDirichletOccupation_subset S n hε r h))
    rw [hz, rawDirichletOccupation, indicator_of_notMem hY, mul_zero]

theorem rescaleCellWave_permute {N : ℕ} (a : Fin 3 → ℝ) (d : ℝ)
    {F : (Fin N → Fin 3 → ℝ) → ℝ} (hF : ∀ (σ : Equiv.Perm (Fin N)) X, F (X ∘ σ) = F X)
    (σ : Equiv.Perm (Fin N)) (X : Fin N → Fin 3 → ℝ) :
    rescaleCellWave (fun _ ↦ a) d (Module.finrank ℝ (Fin N → Fin 3 → ℝ)) F (X ∘ σ) =
      rescaleCellWave (fun _ ↦ a) d (Module.finrank ℝ (Fin N → Fin 3 → ℝ)) F X := by
  unfold rescaleCellWave
  have harg : d⁻¹ • ((X ∘ σ) - fun _ ↦ a) = (d⁻¹ • (X - fun _ ↦ a)) ∘ σ := by
    funext i j
    rfl
  rw [harg]
  exact congrArg _ (hF σ (d⁻¹ • (X - fun _ ↦ a)))

theorem separation_lt_of_mem_tsupport_placedDirichletOccupation (L S : SideLength) (m : ℕ)
    (q : Fin 3 → Fin m) {d R r ε : ℝ} (hd : 0 < d) (hε : 0 < ε) (hr : 0 < r)
    (hrD : R < d * r) (hw : d * S.val ≤ L.val / 2) {N : ℕ} (n : Occupation N)
    {X : Fin N → Fin 3 → ℝ}
    (hX : X ∈ tsupport (rescaleCellWave (fun _ ↦ dirichletGridCorner L m (d * S.val) q) d
      (Module.finrank ℝ (Fin N → Fin 3 → ℝ)) (separatedDirichletOccupation S n ε r)))
    {i j : Fin N} (hij : i ≠ j) :
    R < torusDistance L (fun k ↦ (X i k : AddCircle L.val)) (fun k ↦ (X j k : AddCircle L.val)) := by
  let Y : Fin N → Fin 3 → ℝ := d⁻¹ • (X - fun _ ↦ dirichletGridCorner L m (d * S.val) q)
  have hY : Y ∈ tsupport (separatedDirichletOccupation S n ε r) := tsupport_rescaleCellWave_subset _ _ _ hX
  have hCell := mem_gridCell_of_mem_rescaled_dirichletConfigurationCell L S m q hd
    (tsupport_separatedDirichletOccupation_subset S n hε r hY)
  have hSep := separation_le_of_mem_tsupport_separatedDirichletOccupation S n ε hr hij hY
  have hy : Y i - Y j = d⁻¹ • (X i - X j) := by
    funext k
    change d⁻¹ * (X i k - dirichletGridCorner L m (d * S.val) q k) -
      d⁻¹ * (X j k - dirichletGridCorner L m (d * S.val) q k) = d⁻¹ * (X i k - X j k)
    ring
  rw [hy, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hd.le)] at hSep
  have hSep' := mul_le_mul_of_nonneg_left hSep hd.le
  rw [← mul_assoc, mul_inv_cancel₀ hd.ne', one_mul] at hSep'
  refine hrD.trans_le (hSep'.trans (norm_sub_le_torusDistance_of_le_half_period L (X i) (X j) ?_))
  intro k
  have hi := abs_le.1 (hCell i k)
  have hj := abs_le.1 (hCell j k)
  exact (abs_le.2 ⟨by linarith [hi.1, hj.2], by linarith [hi.2, hj.1]⟩).trans hw

theorem trialBoltzmannWeight_rescaleCellWave (ρ : ℝ) (hρ : 0 < ρ) (T : Temperature)
    {N : ℕ} (a : Fin N → Fin 3 → ℝ) {F : (Fin N → Fin 3 → ℝ) → ℝ} (hF : Differentiable ℝ F) :
    trialBoltzmannWeight T
      (cellWaveSquaredNorm (rescaleCellWave a (densityLength ρ) (Module.finrank ℝ (Fin N → Fin 3 → ℝ)) F))
      (cellWaveKineticEnergy (rescaleCellWave a (densityLength ρ) (Module.finrank ℝ (Fin N → Fin 3 → ℝ)) F)) =
      dirichletTrialWeight (scaledInverseTemperature ρ T) (cellWaveSquaredNorm F) (cellWaveKineticEnergy F) := by
  simp only [cellWaveSquaredNorm, integral_rescaleCellWave_sq a (densityLength_pos hρ), cellWaveKineticEnergy,
    integral_fderiv_rescaleCellWave_sq a (densityLength_pos hρ) hF, ← Finset.mul_sum]
  unfold trialBoltzmannWeight dirichletTrialWeight scaledInverseTemperature
  congr 2
  field_simp [T.property.ne', (densityLength_pos hρ).ne', Real.pi_ne_zero]

end
end BoseEinstein
