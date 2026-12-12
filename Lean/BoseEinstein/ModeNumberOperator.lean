import BoseEinstein.ModeProjection

/-!
# The mode number operator on a symmetrized row

The sum of the labelled projections preserves the bosonic space.
Consequently the squared norms can be written as a sum of pairings
against the original row and the once-symmetrized row.
-/

namespace BoseEinstein

open scoped ENNReal InnerProductSpace

noncomputable section

private theorem re_inner_labelledModeProjection (b : Box) (root : Fin b.particles) (q : Mode)
    (u : ConfigurationL2 b) :
    (⟪u, labelledModeProjection b root q u⟫_ℂ).re = ‖labelledModeProjection b root q u‖ ^ 2 := by
  let D := labelledModeProjection b root q
  let B := configurationFourierBasis b
  have h : ⟪u, D u⟫_ℂ = ⟪D u, D u⟫_ℂ := by
    rw [← B.repr.inner_map_map u (D u), ← B.repr.inner_map_map (D u) (D u)]
    simp only [lp.inner_eq_tsum]
    apply tsum_congr
    intro k
    have hD : B.repr (D u) k = (if k root = q then (1 : ℂ) else 0) * B.repr u k :=
      repr_diagonalInBasis_apply _ _ _ _ u k
    rw [hD]
    split <;> simp
  change (⟪u, D u⟫_ℂ).re = ‖D u‖ ^ 2
  rw [h]
  exact (norm_sq_eq_re_inner (𝕜 := ℂ) (D u)).symm

/-- The sum of the one-particle momentum projections over the particle labels. -/
def modeNumberOperator (b : Box) (q : Mode) : ConfigurationL2 b →L[ℂ] ConfigurationL2 b :=
  ∑ j : Fin b.particles, labelledModeProjection b j q

private theorem modeNumberOperator_apply_basis (b : Box) (q : Mode) (k : ModeAssignment b.particles) :
    modeNumberOperator b q (configurationFourierBasis b k) =
      ((assignmentOccupation k).counts q : ℂ) • configurationFourierBasis b k := by
  classical
  simp only [modeNumberOperator, sum_apply, labelledModeProjection_apply_basis]
  rw [assignmentOccupation_count, Fintype.card_subtype, ← Finset.sum_filter, Finset.sum_const,
    Nat.cast_smul_eq_nsmul]

private theorem modeNumberOperator_commutes_relabel (b : Box) (q : Mode)
    (σ : Equiv.Perm (Fin b.particles)) (u : ConfigurationL2 b) :
    relabelL2 b σ (modeNumberOperator b q u) = modeNumberOperator b q (relabelL2 b σ u) := by
  let R := (relabelL2 b σ).toContinuousLinearMap
  let D := modeNumberOperator b q
  have h : R.comp D = D.comp R := by
    have hd : Dense (Submodule.span ℂ (Set.range (configurationFourierBasis b)) : Set (ConfigurationL2 b)) := by
      rw [dense_iff_closure_eq, ← Submodule.topologicalClosure_coe, (configurationFourierBasis b).dense_span]
      rfl
    apply ContinuousLinearMap.ext_on hd
    rintro _ ⟨k, rfl⟩
    change relabelL2 b σ (modeNumberOperator b q (configurationFourierBasis b k)) =
      modeNumberOperator b q (relabelL2 b σ (configurationFourierBasis b k))
    rw [modeNumberOperator_apply_basis, map_smul, relabelL2_configurationFourierBasis,
      modeNumberOperator_apply_basis, assignmentOccupation_perm]
  exact DFunLike.congr_fun h u

private theorem modeNumberOperator_mem_bosonic (b : Box) (q : Mode) (u : BosonicL2 b) :
    modeNumberOperator b q u.val ∈ bosonicSubmodule b := by
  rw [mem_bosonicSubmodule, isBosonic_iff_fixed]
  intro σ
  rw [modeNumberOperator_commutes_relabel]
  exact congrArg (modeNumberOperator b q)
    ((isBosonic_iff_fixed b u.val).mp ((mem_bosonicSubmodule b u.val).mp u.property) σ)

/-- Pairing one unprojected row with one projected row keeps one permutation sum. -/
theorem particles_mul_norm_sq_labelledModeProjection_proj (b : Box) (root : Fin b.particles)
    (q : Mode) (r : ConfigurationL2 b) :
    let u := (bosonicSubmodule b).orthogonalProjectionOnto r
    (b.particles : ℝ) * ‖labelledModeProjection b root q u.val‖ ^ 2 =
      ∑ j : Fin b.particles, (⟪r, labelledModeProjection b j q u.val⟫_ℂ).re := by
  let u := (bosonicSubmodule b).orthogonalProjectionOnto r
  have heq (j : Fin b.particles) :
      ‖labelledModeProjection b j q u.val‖ ^ 2 = ‖labelledModeProjection b root q u.val‖ ^ 2 :=
    (ENNReal.ofReal_eq_ofReal_iff (sq_nonneg _) (sq_nonneg _)).mp
      (norm_sq_labelledModeProjection_eq b q u j root)
  have hP := (bosonicSubmodule b).starProjection_inner_eq_zero r (modeNumberOperator b q u.val)
    (modeNumberOperator_mem_bosonic b q u)
  rw [inner_sub_left, sub_eq_zero] at hP
  have hsum (x : ConfigurationL2 b) :
      (⟪x, modeNumberOperator b q u.val⟫_ℂ).re =
        ∑ j : Fin b.particles, (⟪x, labelledModeProjection b j q u.val⟫_ℂ).re := by
    rw [modeNumberOperator, sum_apply, inner_sum]
    exact map_sum Complex.reCLM _ _
  change (b.particles : ℝ) * ‖labelledModeProjection b root q u.val‖ ^ 2 =
    ∑ j : Fin b.particles, (⟪r, labelledModeProjection b j q u.val⟫_ℂ).re
  calc
    _ = ∑ j : Fin b.particles, ‖labelledModeProjection b j q u.val‖ ^ 2 := by
      simp only [heq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ = ∑ j : Fin b.particles, (⟪u.val, labelledModeProjection b j q u.val⟫_ℂ).re :=
      Finset.sum_congr rfl (fun j _ ↦ (re_inner_labelledModeProjection b j q u.val).symm)
    _ = (⟪u.val, modeNumberOperator b q u.val⟫_ℂ).re := (hsum u.val).symm
    _ = (⟪r, modeNumberOperator b q u.val⟫_ℂ).re := congrArg Complex.re hP.symm
    _ = _ := hsum r

end
end BoseEinstein
