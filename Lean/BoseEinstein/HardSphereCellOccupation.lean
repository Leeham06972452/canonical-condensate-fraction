import BoseEinstein.HardSphereSpace
import BoseEinstein.RootConfiguration

/-!
# Hard-core occupancy of a small cell

A cell of diameter at most the hard-core radius contains at most one
particle. For a symmetric squared wave this gives a bound on the
root-position mass multiplied by the particle number.
-/

namespace BoseEinstein

open MeasureTheory Set Filter
open scoped ENNReal

noncomputable section

/-- Two different labels cannot occupy the same cell of diameter at most the core radius. -/
theorem hardSphere_cell_labels_eq (b : Box) {a : ℝ} {Q : Set (Torus b.side)}
    (hQ : ∀ x ∈ Q, ∀ y ∈ Q, torusDistance b.side x y ≤ a)
    {X : Configuration b} (hX : X ∈ hardSphereDomain b a)
    {i j : Fin b.particles} (hi : X i ∈ Q) (hj : X j ∈ Q) : i = j := by
  by_contra h
  exact ((mem_hardSphereDomain_iff_ne b a X).mp hX i j h).not_ge (hQ _ hi _ hj)

set_option maxHeartbeats 550000 in
/-- The first marginal of a symmetric nonnegative weight on hard-core
configurations has mass at most one particle's share on such a cell. -/
theorem hardSphere_cell_root_mass_le (b : Box) (root : Fin b.particles)
    {a : ℝ} {Q : Set (Torus b.side)} (hQ : MeasurableSet Q)
    (hDiam : ∀ x ∈ Q, ∀ y ∈ Q, torusDistance b.side x y ≤ a)
    {g : Configuration b → ℝ≥0∞} (hg : AEMeasurable g volume)
    (hSymm : ∀ σ : Equiv.Perm (Fin b.particles),
      (fun X ↦ g (relabelConfiguration b σ X)) =ᵐ[volume] g)
    (hSupp : ∀ᵐ X ∂(volume : Measure (Configuration b)), X ∉ hardSphereDomain b a → g X = 0) :
    (b.particles : ℝ≥0∞) * (∫⁻ X in (fun X : Configuration b ↦ X root) ⁻¹' Q, g X) ≤ ∫⁻ X, g X := by
  classical
  let U (i : Fin b.particles) := (fun X : Configuration b ↦ X i) ⁻¹' Q
  let G (i : Fin b.particles) := (U i).indicator g
  have hU (i : Fin b.particles) : MeasurableSet (U i) := measurable_pi_apply i hQ
  have hG (i : Fin b.particles) : AEMeasurable (G i) volume := hg.indicator (hU i)
  have hSwap (i : Fin b.particles) : (∫⁻ X, G i X) = ∫⁻ X, G root X := by
    let σ := Equiv.swap root i
    let F := relabelConfiguration b σ
    have hF : MeasurePreserving F volume volume := measurePreserving_relabelConfiguration b σ
    have hroot (X : Configuration b) : F X root = X i := by
      rw [relabelConfiguration_apply, Equiv.swap_apply_left]
    calc
      _ = ∫⁻ X, G root (F X) := by
        apply lintegral_congr_ae
        filter_upwards [hSymm σ] with X hX
        have hmem : F X ∈ U root ↔ X ∈ U i := by
          change F X root ∈ Q ↔ X i ∈ Q
          rw [hroot]
        by_cases hi : X ∈ U i
        · rw [show G i X = g X from Set.indicator_of_mem hi _,
            show G root (F X) = g (F X) from Set.indicator_of_mem (hmem.mpr hi) _]
          exact hX.symm
        · rw [show G i X = 0 from Set.indicator_of_notMem hi _,
            show G root (F X) = 0 from Set.indicator_of_notMem (fun h ↦ hi (hmem.mp h)) _]
      _ = _ := hF.lintegral_comp_emb F.measurableEmbedding (G root)
  have hPoint : ∀ᵐ X ∂(volume : Measure (Configuration b)), (∑ i, G i X) ≤ g X := by
    filter_upwards [hSupp] with X hX
    by_cases ha : X ∈ hardSphereDomain b a
    · by_cases h : ∃ i, X ∈ U i
      · obtain ⟨i, hi⟩ := h
        rw [Finset.sum_eq_single i]
        · rw [show G i X = g X from Set.indicator_of_mem hi _]
        · intro j _ hj
          have hjQ : X ∉ U j := fun hq ↦ hj (hardSphere_cell_labels_eq b hDiam ha hq hi)
          exact Set.indicator_of_notMem hjQ _
        · simp
      · have hNot (i : Fin b.particles) : X ∉ U i := fun hi ↦ h ⟨i, hi⟩
        simp only [G, Set.indicator_of_notMem (hNot _), Finset.sum_const_zero, zero_le]
    · simp only [G, Set.indicator_apply, hX ha, ite_self, Finset.sum_const_zero, le_rfl]
  calc
    _ = ∑ i : Fin b.particles, ∫⁻ X, G i X := by
      simp_rw [hSwap]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      change _ = (b.particles : ℝ≥0∞) * ∫⁻ X, (U root).indicator g X
      rw [lintegral_indicator (hU root)]
    _ = ∫⁻ X, ∑ i, G i X := (lintegral_finsetSum' _ (fun i _ ↦ hG i)).symm
    _ ≤ _ := lintegral_mono_ae hPoint

/-- The local mass estimate applies directly to a bosonic hard-sphere wave. -/
theorem hardSphereL2_cell_root_mass_le (b : Box) (root : Fin b.particles)
    {a : ℝ} {Q : Set (Torus b.side)} (hQ : MeasurableSet Q)
    (hDiam : ∀ x ∈ Q, ∀ y ∈ Q, torusDistance b.side x y ≤ a) (ψ : HardSphereL2 b a) :
    (b.particles : ℝ≥0∞) * (∫⁻ X in (fun X : Configuration b ↦ X root) ⁻¹' Q, ‖ψ.val.val X‖ₑ ^ 2) ≤
      ∫⁻ X, ‖ψ.val.val X‖ₑ ^ 2 := by
  let f := ψ.val.val
  let G (X : Configuration b) := ‖f X‖ₑ ^ 2
  have hMeas : AEMeasurable G volume := (Lp.aestronglyMeasurable f).enorm.pow_const 2
  have hBos := (mem_bosonicSubmodule b f).mp ψ.val.property
  have hSym (σ : Equiv.Perm (Fin b.particles)) :
      (fun X ↦ G (relabelConfiguration b σ X)) =ᵐ[volume] G := by
    filter_upwards [hBos σ] with X hX
    unfold G
    rw [show relabelConfiguration b σ X = fun i ↦ X (σ i) from
      funext fun i ↦ relabelConfiguration_apply b σ X i, hX]
  have hH := (mem_hardSphereSubmodule b a ψ.val).mp ψ.property
  have hSupp : ∀ᵐ X ∂(volume : Measure (Configuration b)), X ∉ hardSphereDomain b a → G X = 0 := by
    filter_upwards [hH] with X hX hOut
    simp only [G, f, hX hOut, enorm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)]
  exact hardSphere_cell_root_mass_le b root hQ hDiam hMeas hSym hSupp

end
end BoseEinstein
