import BoseEinstein.CanonicalSelectedHusimiPOVM
import BoseEinstein.FockSelectedHusimi
import BoseEinstein.FockModeMeasurement
import BoseEinstein.CountableQuantumPOVM

/-!
# Periodic Fock coherent effects in actual occupation coordinates
-/

namespace BoseEinstein

open MeasureTheory Set Filter
open scoped BigOperators ENNReal InnerProductSpace

noncomputable section

/-- The physical periodic bosonic Hilbert sum over all particle sectors. -/
abbrev PeriodicBosonicFock (L : SideLength) := lp (fun n : ℕ ↦ BosonicL2 ⟨n, L⟩) 2

instance (L : SideLength) : CompleteSpace (PeriodicBosonicFock L) := by
  let _ : ∀ n : ℕ, CompleteSpace (BosonicL2 ⟨n, L⟩) := fun n ↦
    (isClosed_bosonicSubmodule ⟨n, L⟩).isComplete.completeSpace_coe
  exact lp.completeSpace

private def periodicOccupationVector (L : SideLength) (k : GrandOccupation) : PeriodicBosonicFock L :=
  lp.single 2 k.1 (occupationBasis ⟨k.1, L⟩ k.2)

private theorem inner_periodicOccupationVector (L : SideLength) (k : GrandOccupation) (ψ : PeriodicBosonicFock L) :
    ⟪periodicOccupationVector L k, ψ⟫_ℂ = ⟪occupationBasis ⟨k.1, L⟩ k.2, ψ k.1⟫_ℂ :=
  lp.inner_single_left _ _ _

private theorem orthonormal_periodicOccupationVector (L : SideLength) :
    Orthonormal ℂ (periodicOccupationVector L) := by
  classical
  rw [orthonormal_iff_ite]
  rintro ⟨n, a⟩ ⟨m, d⟩
  rw [inner_periodicOccupationVector]
  by_cases hn : n = m
  · subst m
    change ⟪occupationBasis ⟨n, L⟩ a, (lp.single 2 n (occupationBasis ⟨n, L⟩ d) : PeriodicBosonicFock L) n⟫_ℂ =
      if (⟨n, a⟩ : GrandOccupation) = ⟨n, d⟩ then 1 else 0
    rw [lp.single_apply_self, orthonormal_iff_ite.mp (occupationBasis ⟨n, L⟩).orthonormal]
    simp
  · change ⟪occupationBasis ⟨n, L⟩ a, (lp.single 2 m (occupationBasis ⟨m, L⟩ d) : PeriodicBosonicFock L) n⟫_ℂ =
      if (⟨n, a⟩ : GrandOccupation) = ⟨m, d⟩ then 1 else 0
    rw [lp.single_apply_ne _ _ _ hn, inner_zero_right, ite_eq_right (fun h ↦ hn (congrArg Sigma.fst h))]

private theorem periodicOccupationVector_orthogonal_eq_bot (L : SideLength) :
    (Submodule.span ℂ (range (periodicOccupationVector L)))ᗮ = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro ψ hψ
  apply lp.ext
  funext n
  let B := occupationBasis ⟨n, L⟩
  change ψ n = 0
  apply B.repr.injective
  apply lp.ext
  funext a
  have h := (Submodule.mem_orthogonal _ _).mp hψ (periodicOccupationVector L ⟨n, a⟩)
    (Submodule.subset_span (mem_range_self (⟨n, a⟩ : GrandOccupation)))
  rw [inner_periodicOccupationVector] at h
  simpa only [HilbertBasis.repr_apply_apply, map_zero, lp.coeFn_zero, Pi.zero_apply] using h

/-- The physical occupation vectors give a complete Hilbert basis
on the full periodic Fock space. -/
def periodicOccupationBasis (L : SideLength) : HilbertBasis GrandOccupation ℂ (PeriodicBosonicFock L) :=
  HilbertBasis.mkOfOrthogonalEqBot (orthonormal_periodicOccupationVector L)
    (periodicOccupationVector_orthogonal_eq_bot L)

theorem periodicOccupationBasis_apply (L : SideLength) (k : GrandOccupation) :
    periodicOccupationBasis L k = lp.single 2 k.1 (occupationBasis ⟨k.1, L⟩ k.2) := by
  rw [periodicOccupationBasis, HilbertBasis.coe_mkOfOrthogonalEqBot]
  rfl

variable {X : Type*} [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X]

/-- The selected coherent effects on full Fock are block diagonal in
the particle number. The interacting trial and ideal reference both have
this number-diagonal form. -/
def fockSelectedHusimiPartitionEffect (L : SideLength) (S : Finset Mode)
    {D : (S → ℂ) → X} (hD : Measurable D) (x : X) : PeriodicBosonicFock L →L[ℂ] PeriodicBosonicFock L :=
  hilbertSumEffect (fun n ↦ selectedHusimiPartitionEffect ⟨n, L⟩ S hD x) zero_le_one
    (fun n ↦ norm_selectedHusimiPartitionEffect_le ⟨n, L⟩ S hD x)

theorem fockSelectedHusimiPartitionEffect_nonneg (L : SideLength) (S : Finset Mode)
    {D : (S → ℂ) → X} (hD : Measurable D) (x : X) (ψ : PeriodicBosonicFock L) :
    0 ≤ (⟪ψ, fockSelectedHusimiPartitionEffect L S hD x ψ⟫_ℂ).re :=
  hilbertSumEffect_nonneg _ _ _ (fun n ↦ selectedHusimiPartitionEffect_nonneg ⟨n, L⟩ S hD x) ψ

theorem fockSelectedHusimiPartitionEffect_isSymmetric (L : SideLength) (S : Finset Mode)
    {D : (S → ℂ) → X} (hD : Measurable D) (x : X) :
    (fockSelectedHusimiPartitionEffect L S hD x).toLinearMap.IsSymmetric :=
  hilbertSumEffect_isSymmetric _ _ _ (fun n ↦ selectedHusimiPartitionEffect_isSymmetric ⟨n, L⟩ S hD x)

theorem sum_fockSelectedHusimiPartitionEffect (L : SideLength) (S : Finset Mode)
    {D : (S → ℂ) → X} (hD : Measurable D) :
    (∑ x, (fockSelectedHusimiPartitionEffect L S hD x).toLinearMap) = LinearMap.id :=
  hilbertSumEffect_partition _ _ _ (fun n ↦ sum_selectedHusimiPartitionEffect ⟨n, L⟩ S hD)

theorem fockSelectedHusimiPartitionEffect_single (L : SideLength) (S : Finset Mode)
    {D : (S → ℂ) → X} (hD : Measurable D) (x : X) (n : ℕ) (ψ : BosonicL2 ⟨n, L⟩) :
    (⟪(lp.single 2 n ψ : PeriodicBosonicFock L),
      fockSelectedHusimiPartitionEffect L S hD x (lp.single 2 n ψ)⟫_ℂ).re =
      (∫⁻ z in D ⁻¹' {x}, selectedHusimiVectorDensity ⟨n, L⟩ S ψ z).toReal := by
  rw [lp.inner_single_left]
  change (⟪ψ, selectedHusimiPartitionEffect ⟨n, L⟩ S hD x ((lp.single 2 n ψ : PeriodicBosonicFock L) n)⟫_ℂ).re = _
  rw [lp.single_apply_self, selectedHusimiPartitionEffect_probability]

end
end BoseEinstein
