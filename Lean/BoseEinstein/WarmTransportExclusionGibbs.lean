import BoseEinstein.WarmTransportExclusion
import BoseEinstein.DeletionTransportNormalizeExterior
import BoseEinstein.DeletionTransportNormalizeExterior

/-! The exclusion estimate for the exact warm Gibbs coordinate section. -/

namespace BoseEinstein

open MeasureTheory Set OpenArmFreezeContext
open scoped Classical ENNReal

noncomputable section

namespace DeletionTransportSurvivorGeometry

variable {I A X P V : Type*} [DecidableEq I] [DecidableEq P] [DecidableEq V]
  {C : OpenArmFreezeContext I A X P V} {S : Finset I} {d : I → OpenArmFreezeRecord A X}
  {L : SideLength} {r : ℝ} (G : DeletionTransportSurvivorGeometry C S d L r)

open private deletionPositionGibbsWeight_update from BoseEinstein.DeletionTransportGibbsSiteSlice

/-- The conditional probability in the exact complete Gibbs law can be
replaced by the unary hit probability. The geometric bound counts distinct
other labels near the root's support, even when the complete Gibbs graph is
written with both orientations and has volume-dependent total degree. -/
theorem terminalEndpointCompleteGibbsMass_sub_le {J : Type*} [Fintype J] [DecidableEq J]
    (labels : J ↪ I) (hLabels : ∀ j, labels j ∈ C.terminalSurvivors S d)
    (u : J → Torus L) (i : J) (f : J → Torus L → ℝ) (Q : Set (Torus L))
    (hSupport : ∀ j ≠ i, torusDistance L (G.anchor (labels j)) (u j) ≤ 6 * r)
    (hr : 0 < r) {s M : ℝ} (hs : 0 ≤ s) (hsr : s ≤ r) (hM₀ : 0 ≤ M)
    (hf : Integrable (f i) volume) (hf₀ : ∀ᵐ x ∂(volume : Measure (Torus L)), 0 ≤ f i x)
    (hf₁ : (∫ x, f i x) = 1) (hM : ∀ᵐ x ∂(volume : Measure (Torus L)), f i x ≤ M)
    (hUnarySupport : ∀ x, f i x ≠ 0 → torusDistance L (G.anchor (labels i)) x ≤ 6 * r)
    (hSmall : M * ((C.anchorCap : ℝ) * (4 * Real.pi * s ^ 3)) < 1) :
    let E := Finset.univ.filter fun e : J × J ↦ e.1 ≠ e.2
    let bad := fun x y ↦ torusDistance L x y ≤ s
    (0 < ∫ x, deletionPositionGibbsWeight E f (fun x y ↦ if bad x y then 0 else 1)
      (Function.update u i x)) →
    |deletionEndpointGibbsSiteMass (μ := volume) E f bad u i Q - ∫ x in Q, f i x| ≤
      M * ((C.anchorCap : ℝ) * (4 * Real.pi * s ^ 3)) := by
  intro E bad hSection
  let surviving := (Finset.univ.erase i).map labels
  let pos := Function.extend labels u G.anchor
  let allowed := deletionRetainedFixedAllowed L surviving pos s
  let weight x := deletionPositionGibbsWeight E f (fun x y ↦ if bad x y then 0 else 1)
    (Function.update u i x)
  have hSurviving : surviving ⊆ C.terminalSurvivors S d := by
    intro j hj
    obtain ⟨k, _, rfl⟩ := Finset.mem_map.mp hj
    exact hLabels k
  have hPos (j : J) : pos (labels j) = u j := labels.injective.extend_apply u G.anchor j
  have hSupported (j : I) (hj : j ∈ surviving) : torusDistance L (G.anchor j) (pos j) ≤ 6 * r := by
    obtain ⟨k, hk, rfl⟩ := Finset.mem_map.mp hj
    rw [hPos]
    exact hSupport k (Finset.mem_erase.mp hk).1
  have hAllowed : (⋃ e ∈ deletionIncidentEdges E i, deletionSiteForbidden bad u i e)ᶜ = allowed := by
    apply congrArg Set.compl
    ext x
    change (x ∈ ⋃ e ∈ deletionIncidentEdges E i, deletionSiteForbidden bad u i e) ↔
      (x ∈ ⋃ j ∈ surviving, deletionTorusExclusionBall L (pos j) s)
    simp only [mem_iUnion₂]
    constructor
    · rintro ⟨e, he, hx⟩
      obtain ⟨hne, hInc⟩ : e.1 ≠ e.2 ∧ (e.1 = i ∨ e.2 = i) := by
        simpa only [E, deletionIncidentEdges, Finset.mem_filter, Finset.mem_univ, true_and] using he
      change torusDistance L (Function.update u i x e.1) (Function.update u i x e.2) ≤ s at hx
      rcases hInc with hFirst | hSecond
      · have hj : e.2 ≠ i := fun h ↦ hne (hFirst.trans h.symm)
        refine ⟨labels e.2, Finset.mem_map.mpr ⟨e.2, Finset.mem_erase.mpr ⟨hj, Finset.mem_univ _⟩, rfl⟩, ?_⟩
        change torusDistance L (pos (labels e.2)) x ≤ s
        rw [hFirst, Function.update_self, Function.update_of_ne hj, torusDistance_comm] at hx
        rwa [hPos]
      · have hj : e.1 ≠ i := fun h ↦ hne (h.trans hSecond.symm)
        refine ⟨labels e.1, Finset.mem_map.mpr ⟨e.1, Finset.mem_erase.mpr ⟨hj, Finset.mem_univ _⟩, rfl⟩, ?_⟩
        change torusDistance L (pos (labels e.1)) x ≤ s
        rw [hSecond, Function.update_self, Function.update_of_ne hj] at hx
        rwa [hPos]
    · rintro ⟨j, hj, hx⟩
      obtain ⟨k, hk, rfl⟩ := Finset.mem_map.mp hj
      have hki := (Finset.mem_erase.mp hk).1
      refine ⟨(k, i), ?_, ?_⟩
      · simp [E, deletionIncidentEdges, hki]
      · change torusDistance L (Function.update u i x k) (Function.update u i x i) ≤ s
        rw [Function.update_of_ne hki, Function.update_self]
        simpa only [deletionTorusExclusionBall, mem_ofPred_eq, hPos] using hx
  let coeff := (∏ j ∈ Finset.univ.erase i, f j (u j)) *
    ∏ e ∈ E.filter (fun e ↦ ¬ (e.1 = i ∨ e.2 = i)), if bad (u e.1) (u e.2) then 0 else 1
  have hWeight : weight = fun x ↦ coeff * allowed.indicator (f i) x := by
    funext x
    unfold weight coeff
    rw [deletionPositionGibbsWeight_update, hAllowed]
  change 0 < ∫ x, weight x at hSection
  rw [hWeight, integral_const_mul] at hSection
  have hCoeff : coeff ≠ 0 := (mul_ne_zero_iff.mp hSection.ne').1
  change |(∫ x in Q, deletionNormalizedDensity volume weight x) - ∫ x in Q, f i x| ≤ _
  rw [hWeight]
  simp only [deletionNormalizedDensity_const_mul _ _ hCoeff]
  exact G.terminalEndpointResampledMass_sub_le surviving hSurviving pos hSupported hr (hLabels i)
    Q hs hsr hM₀ hf hf₀ hf₁ hM hUnarySupport hSmall

end DeletionTransportSurvivorGeometry
end
end BoseEinstein
