import BoseEinstein.ExchangeFillingManyChartHardSphereInputMargin
import BoseEinstein.ExchangeFillingNativeManyChartInteractions

/-! Strict common hard-sphere clearance of all original lower exchange factors. -/
namespace BoseEinstein
namespace ExchangeFillingNativeChartFamily

open Filter MeasureTheory Set
open scoped Classical BigOperators Topology ENNReal
noncomputable section

variable {C : Type*} [Fintype C] [DecidableEq C] [MeasurableSpace C] [MeasurableSingletonClass C]
variable {L M : SideLength} (k : Option C → ℕ) {N : ℕ}
local notation "Labels" => Σ s, Fin (k s)
local notation "Point" => ExchangeFillingManyChartInputPoint C L M
local notation "B" => inputSpeciesBox L M k

omit [DecidableEq C] [MeasurableSpace C] [MeasurableSingletonClass C] in
/-- One compact-support clearance radius works for all the independent hard-sphere core tests. -/
theorem exists_nativeHardSphereProduct_support_margin {a : SideLength}
    (f : ∀ s, SmoothTest (B s) (.hardSphere a)) {R : ℝ} (hR : a.val < R) :
    ∃ d : ℝ, a.val < d ∧ d ≤ R ∧ ∀ s, tsupport (f s).toFun ⊆ hardSphereDomain (B s) d := by
  choose D hD hBound hSupport using fun s ↦ (f s).exists_hardSphere_support_margin hR
  let d := Finset.univ.inf' Finset.univ_nonempty D
  have hLow : a.val < d := by
    rw [Finset.lt_inf'_iff]
    exact fun s _ ↦ hD s
  have hLe (s : Option C) : d ≤ D s := Finset.inf'_le D (Finset.mem_univ s)
  refine ⟨d, hLow, (hLe none).trans (hBound none), fun s z hz ↦ ?_⟩
  have h := (mem_hardSphereDomain_iff_ne (B s) (D s) z).mp (hSupport s hz)
  exact (mem_hardSphereDomain_iff_ne (B s) d z).mpr (fun i j hij ↦ (hLe s).trans_lt (h i j hij))

omit [Fintype C] [MeasurableSpace C] [MeasurableSingletonClass C] in
private theorem inputLivePairWeight_insertSpecies (d : ℝ) (s t : Option C) (hs : s ≠ t)
    (x : Torus (inputSpeciesSide L M s)) (y : Torus (inputSpeciesSide L M t)) :
    inputLivePairWeight (hardCoreTorusPairWeight d L) (hardCoreTorusPairWeight d M)
      (insertSpecies L M s x) (insertSpecies L M t y) = 0 := by
  cases s <;> cases t <;> simp_all [inputLivePairWeight, insertSpecies, tagRoute, livePairWeight]

omit [Fintype C] [MeasurableSpace C] [MeasurableSingletonClass C] in
private theorem inputLivePairWeight_insertSpecies_same (d : ℝ) (s : Option C)
    (x y : Torus (inputSpeciesSide L M s)) :
    inputLivePairWeight (hardCoreTorusPairWeight d L) (hardCoreTorusPairWeight d M)
      (insertSpecies L M s x) (insertSpecies L M s y) = hardCoreTorusPairWeight d (inputSpeciesSide L M s) x y := by
  cases s <;> simp [inputLivePairWeight, insertSpecies, tagRoute, livePairWeight, inputSpeciesSide]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1250000 in
omit [MeasurableSpace C] [MeasurableSingletonClass C] in
private theorem orderedProductValueAt_liveHardCore (E : Labels ≃ Fin N) {a : SideLength}
    (f : ∀ s, SmoothTest (B s) (.hardSphere a)) {d : ℝ}
    (hClear : ∀ s, tsupport (f s).toFun ⊆ hardSphereDomain (B s) d)
    (z : Fin N → Point) (i j : Fin N) (hij : i ≠ j)
    (hNear : inputLivePairWeight (hardCoreTorusPairWeight d L) (hardCoreTorusPairWeight d M) (z i) (z j) ≠ 0) :
    orderedProductValueAt L M k E f z = 0 := by
  by_cases hBranch : z ∘ E ∈ inputSpeciesBranch L M k
  · let X := projectInputSpecies L M k (z ∘ E)
    have hGet (q : Labels) : z (E q) = insertSpecies L M q.1 (X q.1 q.2) := by
      obtain ⟨x, hx⟩ := hBranch q (mem_univ q)
      change insertSpecies L M q.1 x = z (E q) at hx
      have hRead : X q.1 q.2 = x := by
        change readSpecies L M q.1 (z (E q)) = x
        rw [← hx, readSpecies_insertSpecies]
      rw [hRead, hx]
    obtain ⟨⟨s, i⟩, rfl⟩ := E.surjective i
    obtain ⟨⟨t, j⟩, rfl⟩ := E.surjective j
    rw [hGet, hGet] at hNear
    have hs : s = t := by
      by_contra hst
      exact hNear (inputLivePairWeight_insertSpecies d s t hst _ _)
    subst t
    rw [inputLivePairWeight_insertSpecies_same] at hNear
    have hNe : i ≠ j := fun h ↦ hij (congrArg (fun q : Fin (k s) ↦ E ⟨s, q⟩) h)
    have hOutside : X s ∉ hardSphereDomain (B s) d := fun h ↦ hNear (by
      have hFar := (mem_hardSphereDomain_iff_ne (B s) d _).mp h i j hNe
      exact ite_eq_right (not_le.mpr hFar))
    have hZero : (f s).toFun (X s) = 0 := by
      by_contra h
      exact hOutside (hClear s (subset_closure h))
    rw [orderedProductValueAt, orderedProductValue, extendInputSpecies, indicator_of_mem hBranch]
    exact Finset.prod_eq_zero (Finset.mem_univ s) hZero
  · exact indicator_of_notMem hBranch _

omit [MeasurableSpace C] [MeasurableSingletonClass C] in
/-- Symmetrization keeps the same hard-sphere clearance on the physical torus
and each original independent auxiliary torus. -/
theorem symmetricProductValueAt_liveHardCore (E : Labels ≃ Fin N) {a : SideLength}
    (f : ∀ s, SmoothTest (B s) (.hardSphere a)) {d : ℝ}
    (hClear : ∀ s, tsupport (f s).toFun ⊆ hardSphereDomain (B s) d)
    (z : Fin N → Point) (i j : Fin N) (hij : i ≠ j)
    (hNear : inputLivePairWeight (hardCoreTorusPairWeight d L) (hardCoreTorusPairWeight d M) (z i) (z j) ≠ 0) :
    symmetricProductValueAt L M k E f z = 0 := by
  unfold symmetricProductValueAt symmetrizeInputValue
  rw [Finset.sum_eq_zero (fun (σ : Equiv.Perm (Fin N)) _ ↦
    orderedProductValueAt_liveHardCore k E f hClear (z ∘ σ) (σ.symm i) (σ.symm j)
      (σ.symm.injective.ne hij) (by simpa using hNear)), mul_zero]

end
end ExchangeFillingNativeChartFamily
end BoseEinstein
