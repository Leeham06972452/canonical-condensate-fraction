import BoseEinstein.IdealAnnulusCellOccupation
import BoseEinstein.IdealAnnulusCellBoundary
import BoseEinstein.IdealAnnulusCollisionApproximation

/-!
# Smooth separated occupation trials on a Dirichlet cell

A common boundary collar and a common close-pair cutoff are applied to
the normalized occupation waves. The common multiplier is a contraction.
-/

namespace BoseEinstein

open Filter MeasureTheory Set
open scoped BigOperators Topology

noncomputable section

local notation "smoothOrder" => ((⊤ : ℕ∞) : WithTop ℕ∞)

/-- The cutoffs at the outside faces of the cell, applied to every labelled
Cartesian coordinate. -/
def dirichletConfigurationCollar (L : SideLength) {N : ℕ} (ε : ℝ)
    (X : Fin N → Fin 3 → ℝ) : ℝ :=
  ∏ p : Fin N × Fin 3, dirichletIntervalCollar L ε (X p.1 p.2)

theorem dirichletConfigurationCollar_nonneg (L : SideLength) {N : ℕ} (ε : ℝ)
    (X : Fin N → Fin 3 → ℝ) : 0 ≤ dirichletConfigurationCollar L ε X :=
  Finset.prod_nonneg fun _ _ ↦ dirichletIntervalCollar_nonneg L ε _

theorem dirichletConfigurationCollar_le_one (L : SideLength) {N : ℕ} (ε : ℝ)
    (X : Fin N → Fin 3 → ℝ) : dirichletConfigurationCollar L ε X ≤ 1 :=
  Finset.prod_le_one₀ (fun _ _ ↦ dirichletIntervalCollar_nonneg L ε _)
    (fun _ _ ↦ dirichletIntervalCollar_le_one L ε _)

theorem contDiff_dirichletConfigurationCollar (L : SideLength) {N : ℕ} (ε : ℝ) :
    ContDiff ℝ smoothOrder (dirichletConfigurationCollar (N := N) L ε) := by
  unfold dirichletConfigurationCollar
  apply contDiff_prod
  intro p _
  unfold dirichletIntervalCollar
  have hq : ContDiff ℝ smoothOrder (fun X : Fin N → Fin 3 → ℝ ↦ X p.1 p.2) :=
    (contDiff_apply ℝ ℝ p.2).comp (contDiff_apply ℝ (Fin 3 → ℝ) p.1)
  exact (Real.smoothTransition.contDiff.comp ((hq.div_const _).sub contDiff_const)).mul
    (Real.smoothTransition.contDiff.comp (((contDiff_const.sub hq).div_const _).sub contDiff_const))

/-- A normalized Dirichlet occupation with a smooth boundary collar. -/
def collaredDirichletOccupation (L : SideLength) {N : ℕ} (n : Occupation N) (ε : ℝ)
    (X : Fin N → Fin 3 → ℝ) : ℝ :=
  dirichletConfigurationCollar L ε X * dirichletOccupationWave L n X

/-- A smooth occupation wave vanishing both at the sides of its cell and
near close pairs. -/
def separatedDirichletOccupation (L : SideLength) {N : ℕ} (n : Occupation N) (ε r : ℝ)
    (X : Fin N → Fin 3 → ℝ) : ℝ :=
  separationCutoff r X * collaredDirichletOccupation L n ε X

theorem contDiff_collaredDirichletOccupation (L : SideLength) {N : ℕ} (n : Occupation N) (ε : ℝ) :
    ContDiff ℝ smoothOrder (collaredDirichletOccupation L n ε) :=
  (contDiff_dirichletConfigurationCollar L ε).mul (contDiff_dirichletOccupationWave L n)

theorem contDiff_separatedDirichletOccupation (L : SideLength) {N : ℕ} (n : Occupation N) (ε r : ℝ) :
    ContDiff ℝ smoothOrder (separatedDirichletOccupation L n ε r) :=
  (separationCutoff_contDiff r).mul (contDiff_collaredDirichletOccupation L n ε)

theorem dirichletConfigurationCollar_permute (L : SideLength) {N : ℕ} (ε : ℝ)
    (σ : Equiv.Perm (Fin N)) (X : Fin N → Fin 3 → ℝ) :
    dirichletConfigurationCollar L ε (X ∘ σ) = dirichletConfigurationCollar L ε X :=
  Equiv.prod_comp (σ.prodCongr (Equiv.refl (Fin 3))) (fun p ↦ dirichletIntervalCollar L ε (X p.1 p.2))

theorem collaredDirichletOccupation_permute (L : SideLength) {N : ℕ} (n : Occupation N) (ε : ℝ)
    (σ : Equiv.Perm (Fin N)) (X : Fin N → Fin 3 → ℝ) :
    collaredDirichletOccupation L n ε (X ∘ σ) = collaredDirichletOccupation L n ε X := by
  simp only [collaredDirichletOccupation, dirichletConfigurationCollar_permute,
    dirichletOccupationWave_permute]

theorem separatedDirichletOccupation_permute (L : SideLength) {N : ℕ} (n : Occupation N) (ε r : ℝ)
    (σ : Equiv.Perm (Fin N)) (X : Fin N → Fin 3 → ℝ) :
    separatedDirichletOccupation L n ε r (X ∘ σ) = separatedDirichletOccupation L n ε r X := by
  simp only [separatedDirichletOccupation, separationCutoff_permute, collaredDirichletOccupation_permute]

theorem tsupport_dirichletConfigurationCollar_subset (L : SideLength) {N : ℕ} {ε : ℝ} (hε : 0 < ε) :
    tsupport (dirichletConfigurationCollar (N := N) L ε) ⊆
      Icc (fun _ _ ↦ ε) (fun _ _ ↦ L.val - ε) := by
  apply closure_minimal _ isClosed_Icc
  intro X hX
  change dirichletConfigurationCollar L ε X ≠ 0 at hX
  have h (i : Fin N) (j : Fin 3) : X i j ∈ Icc ε (L.val - ε) := by
    have hne : dirichletIntervalCollar L ε (X i j) ≠ 0 := by
      intro hz
      exact hX (Finset.prod_eq_zero (i := (i, j)) (Finset.mem_univ _) hz)
    have hlo : ε ≤ X i j := by
      by_contra! hx
      have hz : X i j / ε - 1 ≤ 0 := sub_nonpos.2 ((div_le_iff₀ hε).2 (by simpa only [one_mul] using hx.le))
      exact hne (by simp only [dirichletIntervalCollar, Real.smoothTransition.zero_of_nonpos hz, zero_mul])
    have hhi : X i j ≤ L.val - ε := by
      by_contra! hx
      have hz : (L.val - X i j) / ε - 1 ≤ 0 := sub_nonpos.2 ((div_le_iff₀ hε).2 (by linarith))
      exact hne (by simp only [dirichletIntervalCollar, Real.smoothTransition.zero_of_nonpos hz, mul_zero])
    exact ⟨hlo, hhi⟩
  exact ⟨fun i j ↦ (h i j).1, fun i j ↦ (h i j).2⟩

theorem tsupport_collaredDirichletOccupation_subset (L : SideLength) {N : ℕ} (n : Occupation N)
    {ε : ℝ} (hε : 0 < ε) :
    tsupport (collaredDirichletOccupation L n ε) ⊆ dirichletConfigurationCell L N := by
  refine (tsupport_mul_subset_left.trans (tsupport_dirichletConfigurationCollar_subset L hε)).trans ?_
  intro X hX
  exact mem_univ_pi.2 fun i ↦ mem_univ_pi.2 fun j ↦
    ⟨hε.trans_le (hX.1 i j), (hX.2 i j).trans_lt (sub_lt_self _ hε)⟩

theorem hasCompactSupport_collaredDirichletOccupation (L : SideLength) {N : ℕ} (n : Occupation N)
    {ε : ℝ} (hε : 0 < ε) : HasCompactSupport (collaredDirichletOccupation L n ε) :=
  isCompact_Icc.of_isClosed_subset (isClosed_tsupport _)
    (tsupport_mul_subset_left.trans (tsupport_dirichletConfigurationCollar_subset L hε))

theorem tsupport_separatedDirichletOccupation_subset (L : SideLength) {N : ℕ} (n : Occupation N)
    {ε : ℝ} (hε : 0 < ε) (r : ℝ) :
    tsupport (separatedDirichletOccupation L n ε r) ⊆ dirichletConfigurationCell L N :=
  tsupport_mul_subset_right.trans (tsupport_collaredDirichletOccupation_subset L n hε)

theorem hasCompactSupport_separatedDirichletOccupation (L : SideLength) {N : ℕ} (n : Occupation N)
    {ε : ℝ} (hε : 0 < ε) (r : ℝ) : HasCompactSupport (separatedDirichletOccupation L n ε r) :=
  isCompact_Icc.of_isClosed_subset (isClosed_tsupport _)
    (tsupport_mul_subset_right.trans
      (tsupport_mul_subset_left.trans (tsupport_dirichletConfigurationCollar_subset L hε)))

theorem separation_le_of_mem_tsupport_separatedDirichletOccupation (L : SideLength) {N : ℕ}
    (n : Occupation N) (ε : ℝ) {r : ℝ} (hr : 0 < r) {i j : Fin N} (hij : i ≠ j)
    {X : Fin N → Fin 3 → ℝ} (hX : X ∈ tsupport (separatedDirichletOccupation L n ε r)) :
    r ≤ ‖X i - X j‖ := by
  revert X
  change tsupport (separatedDirichletOccupation L n ε r) ⊆ {X | r ≤ ‖X i - X j‖}
  apply closure_minimal _ (isClosed_le continuous_const (((continuous_apply i).sub (continuous_apply j)).norm))
  intro X hX
  change r ≤ ‖X i - X j‖
  by_contra! h
  exact (show separatedDirichletOccupation L n ε r X ≠ 0 from hX)
    (by rw [separatedDirichletOccupation, separationCutoff_zero_of_close hr X hij h.le, zero_mul])

/-- Boundary collars are identically one locally at each fixed interior
configuration once the collar width is sufficiently small. -/
theorem eventuallyEq_collaredDirichletOccupation_at_interior (L : SideLength) {N : ℕ}
    (n : Occupation N) {X : Fin N → Fin 3 → ℝ} (hX : X ∈ dirichletConfigurationCell L N) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0,
      collaredDirichletOccupation L n ε =ᶠ[𝓝 X] dirichletOccupationWave L n := by
  let P := Fin N × Fin 3
  have hcoordinate (p : P) : X p.1 p.2 ∈ Ioo 0 L.val := (mem_univ_pi.1 (mem_univ_pi.1 hX p.1)) p.2
  have hsmall (p : P) : ∀ᶠ ε : ℝ in 𝓝[>] 0,
      ε < X p.1 p.2 / 2 ∧ ε < (L.val - X p.1 p.2) / 2 :=
    (((gt_mem_nhds (half_pos (hcoordinate p).1)).and
      (gt_mem_nhds (half_pos (sub_pos.2 (hcoordinate p).2)))).filter_mono nhdsWithin_le_nhds)
  filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ)), Filter.eventually_all.2 hsmall] with ε hε hs
  have hnear (p : P) : ∀ᶠ Y in 𝓝 X, Y p.1 p.2 ∈ Ioo (2 * ε) (L.val - 2 * ε) := by
    have hc : Continuous (fun Y : Fin N → Fin 3 → ℝ ↦ Y p.1 p.2) :=
      (continuous_apply p.2).comp (continuous_apply p.1)
    exact hc.continuousAt.eventually_mem (Ioo_mem_nhds (by linarith [(hs p).1]) (by linarith [(hs p).2]))
  filter_upwards [Filter.eventually_all.2 hnear] with Y hY
  have heq (p : P) : dirichletIntervalCollar L ε (Y p.1 p.2) = 1 :=
    dirichletIntervalCollar_eq_one L hε (hY p).1.le (hY p).2.le
  simp only [collaredDirichletOccupation, dirichletConfigurationCollar, heq, Finset.prod_const_one, one_mul]

end
end BoseEinstein
