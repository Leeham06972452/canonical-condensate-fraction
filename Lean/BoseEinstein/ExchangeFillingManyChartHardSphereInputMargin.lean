import BoseEinstein.ExchangeFillingNativeManyChartGibbsSmooth
import BoseEinstein.ExchangeFillingManyChartSymmetricInputStrictCore

/-! A smooth native hard-sphere input test has a strict positive clearance margin. -/
namespace BoseEinstein

open Set MeasureTheory
open scoped Classical BigOperators Topology
noncomputable section

set_option maxHeartbeats 1400000 in
/-- The compact support of a smooth hard-sphere test is contained in a
slightly smaller allowed set, at a strictly larger radius. -/
theorem SmoothTest.exists_hardSphere_support_margin {b : Box} {a : SideLength}
    (f : SmoothTest b (.hardSphere a)) {R : ℝ} (hR : a.val < R) :
    ∃ d : ℝ, a.val < d ∧ d ≤ R ∧ tsupport f.toFun ⊆ hardSphereDomain b d := by
  by_cases hEmpty : (tsupport f.toFun).Nonempty
  · have hCompact : IsCompact (tsupport f.toFun) := isClosed_closure.isCompact
    have hLocal (i j : Fin b.particles) : ∃ v : ℝ, a.val < v ∧
        (∀ x ∈ tsupport f.toFun, i ≠ j → v ≤ torusDistance b.side (x i) (x j)) := by
      by_cases hij : i = j
      · exact ⟨R, hR, fun _ _ h ↦ (h hij).elim⟩
      let D (x : Configuration b) := torusDistance b.side (x i) (x j)
      have hi : Continuous (fun x : Configuration b ↦ x i) := continuous_apply i
      have hj : Continuous (fun x : Configuration b ↦ x j) := continuous_apply j
      have hD : Continuous D := by
        have h := (continuous_torusDistance b.side).comp (hi.prodMk hj)
        convert h using 1
        rfl
      obtain ⟨x, hx, hMin⟩ := hCompact.exists_isMinOn hEmpty hD.continuousOn
      have hClear : x ∈ hardSphereDomain b a.val := f.support_allowed hx
      exact ⟨D x, (mem_hardSphereDomain_iff_ne b a.val x).1 hClear i j hij, fun _ hy _ ↦ hMin hy⟩
    choose v hv hPair using hLocal
    let w : Option (Fin b.particles × Fin b.particles) → ℝ := Option.elim' R (fun q ↦ v q.1 q.2)
    let d := (Finset.univ.inf' Finset.univ_nonempty w + a.val) / 2
    have hPos : a.val < Finset.univ.inf' Finset.univ_nonempty w := by
      rw [Finset.lt_inf'_iff]
      rintro (_ | ⟨i, j⟩) _
      · exact hR
      · exact hv i j
    have hLe (q : Option (Fin b.particles × Fin b.particles)) :
        Finset.univ.inf' Finset.univ_nonempty w ≤ w q := Finset.inf'_le w (Finset.mem_univ q)
    refine ⟨d, by dsimp [d]; linarith, ?_, ?_⟩
    · have hn := hLe none
      change _ ≤ R at hn
      dsimp [d]
      linarith
    · intro x hx
      apply (mem_hardSphereDomain_iff_ne b d x).2
      intro i j hij
      have h := hLe (some (i, j))
      change _ ≤ v i j at h
      have hx := hPair i j x hx hij
      dsimp [d]
      linarith
  · exact ⟨R, hR, le_rfl, fun x hx ↦ (hEmpty ⟨x, hx⟩).elim⟩

namespace ExchangeFillingNativeChartFamily

open private mem_range_insertSpecies_iff from BoseEinstein.ExchangeFillingNativeManyChartGibbsCore

variable {C : Type} [Fintype C] {L M : SideLength} (k : Option C → ℕ) {N : ℕ}
local notation "Point" => ExchangeFillingManyChartInputPoint C L M
local notation "Labels" => Σ s, Fin (k s)
local notation "B" => inputSpeciesBox L M k
local notation "V[" a "," v "]" => (Option.elim' (Interaction.hardSphere a) v)

set_option maxHeartbeats 1400000 in
private theorem orderedProductValueAt_strictPhysicalClearance
    (E : Labels ≃ Fin N) {a : SideLength} {v : C → Interaction}
    (f : ∀ s, SmoothTest (B s) (V[a,v] s)) {d : ℝ}
    (hClear : tsupport (f none).toFun ⊆ hardSphereDomain (B none) d)
    (z : Fin N → Point) :
    orderedProductValueAt L M k E f z = 0 ∨ ∀ i j : Fin N, i ≠ j →
      ∀ x y : Torus L, z i = .inl x → z j = .inl y → d < torusDistance L x y := by
  by_cases hB : z ∘ E ∈ inputSpeciesBranch L M k
  · let x := projectInputSpecies L M k (z ∘ E)
    by_cases hCore : x none ∈ hardSphereDomain (B none) d
    · right
      intro i j hij y w hi hj
      have hi0 : (E.symm i).1 = none := by
        have h := (mem_range_insertSpecies_iff L M (E.symm i).1 _).mp (hB (E.symm i) (mem_univ _))
        simpa only [Function.comp_apply, E.apply_symm_apply, hi, inputTag] using h.symm
      have hj0 : (E.symm j).1 = none := by
        have h := (mem_range_insertSpecies_iff L M (E.symm j).1 _).mp (hB (E.symm j) (mem_univ _))
        simpa only [Function.comp_apply, E.apply_symm_apply, hj, inputTag] using h.symm
      let i' : Fin (k none) := Fin.cast (congrArg k hi0) (E.symm i).2
      let j' : Fin (k none) := Fin.cast (congrArg k hj0) (E.symm j).2
      have hCast (t : Labels) (ht : t.1 = none) : (⟨none, Fin.cast (congrArg k ht) t.2⟩ : Labels) = t := by
        rcases t with ⟨s, l⟩
        change s = none at ht
        subst s
        rfl
      have hEi : E ⟨none, i'⟩ = i := E.eq_symm_apply.mp (hCast (E.symm i) hi0)
      have hEj : E ⟨none, j'⟩ = j := E.eq_symm_apply.mp (hCast (E.symm j) hj0)
      have hij' : i' ≠ j' := fun hEq ↦ hij (hEi.symm.trans ((congrArg (fun l ↦ E ⟨none, l⟩) hEq).trans hEj))
      have hy : x none i' = y := by simp only [x, projectInputSpecies, Function.comp_apply, hEi, hi, readSpecies]; rfl
      have hw : x none j' = w := by simp only [x, projectInputSpecies, Function.comp_apply, hEj, hj, readSpecies]; rfl
      simpa only [inputSpeciesBox, inputSpeciesSide, hy, hw] using
        (mem_hardSphereDomain_iff_ne (B none) d _).1 hCore i' j' hij'
    · left
      have hZ : (f none).toFun (x none) = 0 := by
        by_contra h
        exact hCore (hClear (subset_closure h))
      rw [orderedProductValueAt, orderedProductValue, extendInputSpecies, indicator_of_mem hB]
      exact Finset.prod_eq_zero (Finset.mem_univ none) hZ
  · exact Or.inl (indicator_of_notMem hB _)

/-- Symmetrization preserves the uniform pointwise clearance of the actual
original physical factor, including when the smooth test is not bosonic. -/
theorem symmetricProductValueAt_strictPhysicalClearance
    (E : Labels ≃ Fin N) {a : SideLength} {v : C → Interaction}
    (f : ∀ s, SmoothTest (B s) (V[a,v] s)) {d : ℝ}
    (hClear : tsupport (f none).toFun ⊆ hardSphereDomain (B none) d)
    (z : Fin N → Point) :
    symmetricProductValueAt L M k E f z = 0 ∨ ∀ i j : Fin N, i ≠ j →
      ∀ x y : Torus L, z i = .inl x → z j = .inl y → d < torusDistance L x y := by
  by_cases hCore : ∀ i j : Fin N, i ≠ j → ∀ x y : Torus L, z i = .inl x → z j = .inl y → d < torusDistance L x y
  · exact Or.inr hCore
  · left
    unfold symmetricProductValueAt symmetrizeInputValue
    rw [Finset.sum_eq_zero (fun (σ : Equiv.Perm (Fin N)) _ ↦ (orderedProductValueAt_strictPhysicalClearance k E f hClear (z ∘ σ)).resolve_right
      (fun hσ ↦ hCore fun i j hij x y hi hj ↦
        hσ (σ.symm i) (σ.symm j) (σ.symm.injective.ne hij) x y (by simpa using hi) (by simpa using hj))), mul_zero]

end ExchangeFillingNativeChartFamily
end
end BoseEinstein
