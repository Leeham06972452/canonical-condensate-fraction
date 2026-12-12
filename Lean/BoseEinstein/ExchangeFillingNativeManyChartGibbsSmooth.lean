import BoseEinstein.ExchangeFillingNativeManyChartScreenSmooth
import BoseEinstein.ExchangeFillingNativeManyChartSymmetricGibbs

/-! Smoothness of the true product input core and of the actual simultaneous Gibbs outputs. -/
namespace BoseEinstein
namespace ExchangeFillingNativeChartFamily

open Set
open scoped BigOperators Classical
noncomputable section

open private taggedProject from BoseEinstein.ExchangeFillingNativeManyChartWeightBound
open private project_translate_origin from BoseEinstein.ExchangeFillingNativeManyChartRotationSmooth

variable {C : Type*} [Fintype C] [DecidableEq C] {L M : SideLength}
local notation "InPoint" => ExchangeFillingManyChartInputPoint C L M
local notation "Coord" => Fin 3 → ℝ
local notation "smoothOrder" => ((⊤ : ℕ∞) : WithTop ℕ∞)

set_option maxHeartbeats 1000000 in
/-- The true original species product of smooth periodic tests is smooth on each fixed tag. -/
theorem inputBranchSmooth_orderedProductValueAt {n : ℕ} (k : Option C → ℕ)
    (E : (Σ s, Fin (k s)) ≃ Fin n) {v : Option C → Interaction}
    (f : ∀ s, SmoothTest (inputSpeciesBox L M k s) (v s)) : InputBranchSmooth (orderedProductValueAt L M k E f) := by
  intro s o p
  let Y (X : Fin n → Coord) (i : Fin n) := taggedProject (o i) (p i) (s i) (X i)
  have hTag (X : Fin n → Coord) : inputTag L M ∘ Y X = s := by
    funext i
    rcases hs : s i with _ | c <;> simp only [Y, Function.comp_apply, taggedProject, hs, inputTag]
  have hMem (X : Fin n → Coord) : Y X ∘ E ∈ inputSpeciesBranch L M k ↔ s = orderedInputAssignment k E := by
    rw [comp_mem_inputSpeciesBranch_iff, nativeAssignmentBranch, Set.mem_ofPred_eq, hTag]
  by_cases hs : s = orderedInputAssignment k E
  · let P (t : Option C) (i : Fin (k t)) : Torus (inputSpeciesSide L M t) :=
      match t with
      | none => o (E ⟨none, i⟩)
      | some c => p (E ⟨some c, i⟩)
    let Z (t : Option C) (X : Fin n → Coord) (i : Fin (k t)) : Coord :=
      X (E ⟨t, i⟩) + localExchangeLift (inputSpeciesSide L M t) 0 (P t i)
    have hZ (t : Option C) : ContDiff ℝ smoothOrder (Z t) :=
      contDiff_pi.2 fun i ↦ (contDiff_apply ℝ Coord (E ⟨t, i⟩)).add contDiff_const
    have hProj (X : Fin n → Coord) (t : Option C) :
        projectInputSpecies L M k (Y X ∘ E) t = projectConfiguration (inputSpeciesBox L M k t) (Z t X) := by
      funext i
      have hst : s (E ⟨t, i⟩) = t := by
        rw [hs]
        simp [orderedInputAssignment]
      rw [projectInputSpecies]
      change readSpecies L M t (Y X (E ⟨t, i⟩)) = _
      cases t with
      | none =>
        simp only [Y, hst, taggedProject, readSpecies, Z, P, inputSpeciesBox, inputSpeciesSide]
        exact (project_translate_origin L (o (E ⟨none, i⟩)) 0 (X (E ⟨none, i⟩))).trans (add_zero _)
      | some t =>
        simp only [Y, hst, taggedProject, readSpecies, Z, P, inputSpeciesBox, inputSpeciesSide]
        exact (project_translate_origin M (p (E ⟨some t, i⟩)) 0 (X (E ⟨some t, i⟩))).trans (add_zero _)
    have h : ContDiff ℝ smoothOrder (fun X : Fin n → Coord ↦
        ∏ t, (f t).toFun (projectConfiguration (inputSpeciesBox L M k t) (Z t X))) :=
      contDiff_prod fun t _ ↦ (f t).smooth.comp (hZ t)
    convert h using 1
    funext X
    change orderedProductValueAt L M k E f (Y X) = _
    rw [orderedProductValueAt, orderedProductValue, extendInputSpecies, indicator_of_mem ((hMem X).2 hs)]
    exact Finset.prod_congr rfl fun t _ ↦ congrArg (f t).toFun (hProj X t)
  · convert (contDiff_const : ContDiff ℝ smoothOrder (fun _ : Fin n → Coord ↦ (0 : ℂ))) using 1
    funext X
    change orderedProductValueAt L M k E f (Y X) = 0
    rw [orderedProductValueAt, orderedProductValue, extendInputSpecies, indicator_of_notMem (fun h ↦ hs ((hMem X).1 h))]

omit [Fintype C] [DecidableEq C] in
private theorem inputBranchSmooth_relabel {n : ℕ} {U : (Fin n → InPoint) → ℂ}
    (hU : InputBranchSmooth U) (σ : Equiv.Perm (Fin n)) : InputBranchSmooth (fun x ↦ U (x ∘ σ)) := by
  intro s o p
  have h : ContDiff ℝ smoothOrder (fun X : Fin n → Coord ↦ X ∘ σ) :=
    contDiff_pi.2 fun i ↦ contDiff_apply ℝ Coord (σ i)
  exact (hU (s ∘ σ) (o ∘ σ) (p ∘ σ)).comp h

/-- The actual normalized symmetrized independent product stays in the native smooth core. -/
theorem inputBranchSmooth_symmetricProductValueAt {n : ℕ} (k : Option C → ℕ)
    (E : (Σ s, Fin (k s)) ≃ Fin n) {v : Option C → Interaction}
    (f : ∀ s, SmoothTest (inputSpeciesBox L M k s) (v s)) : InputBranchSmooth (symmetricProductValueAt L M k E f) := by
  have hU := inputBranchSmooth_orderedProductValueAt k E f
  intro s o p
  unfold symmetricProductValueAt symmetrizeInputValue
  exact contDiff_const.mul (ContDiff.sum fun σ _ ↦ inputBranchSmooth_relabel hU σ s o p)

end
end ExchangeFillingNativeChartFamily
end BoseEinstein
