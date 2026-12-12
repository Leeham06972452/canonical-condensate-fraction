import BoseEinstein.DeletionTransportJointRouteProjection
import BoseEinstein.DeletionTransportRouteComparison

/-! # Positive actual route sections and the local endpoint bound -/

namespace BoseEinstein

open Filter MeasureTheory Set
open scoped ENNReal MeasureTheory

open private deletionSectionUpdate_eq_split_symm from BoseEinstein.DeletionTransportSectionDisintegration

noncomputable section

variable {A : Type*} [Fintype A] [DecidableEq A] {m : ℕ}

/-- The endpoints see at most the original anchor cap, including the
unselected labels and the surviving route labels. -/
theorem deletionOrderedRouteEndpointAnchorCounts (L : SideLength) (mark : Fin (m + 1) ↪ A)
    (anchor : A → Torus L) {r : ℝ} (hr : 0 ≤ r) {d : ℕ}
    (hCap : ∀ a, (deletionTorusAnchorNeighbors L anchor (50 * r) a).card ≤ d) :
    let S := deletionOrderedRouteSupport mark
    let K := {a // a ∉ S}
    (((Finset.univ : Finset (K ⊕ Fin m)).filter fun j ↦
      torusDistance L (anchor (mark 0)) (Sum.elim (fun k : K ↦ anchor k)
        (fun i ↦ anchor (mark i.succ)) j) ≤ 13 * r).card ≤ d) ∧
    (((Finset.univ : Finset (K ⊕ Fin m)).filter fun j ↦
      torusDistance L (anchor (mark (Fin.last m))) (Sum.elim (fun k : K ↦ anchor k)
        (fun i ↦ anchor (mark i.castSucc)) j) ≤ 13 * r).card ≤ d) := by
  classical
  intro S K
  have hCount (slots : Fin m ↪ Fin (m + 1)) (k : Fin (m + 1)) :
      ((Finset.univ : Finset (K ⊕ Fin m)).filter fun j ↦
        torusDistance L (anchor (mark k)) (Sum.elim (fun a : K ↦ anchor a)
          (fun i ↦ anchor (mark (slots i))) j) ≤ 13 * r).card ≤ d := by
    let names : (K ⊕ Fin m) ↪ A :=
      ⟨Sum.elim Subtype.val (mark ∘ slots),
        Subtype.val_injective.sumElim (mark.injective.comp slots.injective)
          (fun a i h ↦ a.property (Finset.mem_map.mpr ⟨slots i, Finset.mem_univ _, h.symm⟩))⟩
    refine (Finset.card_le_card_of_injOn names (t := deletionTorusAnchorNeighbors L anchor
      (50 * r) (mark k)) ?_ names.injective.injOn).trans (hCap (mark k))
    intro i hi
    have hNear := (Finset.mem_filter.mp hi).2
    have hName : (Sum.elim (fun a : K ↦ anchor a) (fun i ↦ anchor (mark (slots i))) i) =
        anchor (names i) := by cases i <;> rfl
    rw [hName] at hNear
    exact (mem_deletionTorusAnchorNeighbors ..).mpr (hNear.trans (by linarith))
  exact ⟨hCount (Fin.succEmb m) 0, hCount Fin.castSuccEmb (Fin.last m)⟩

private theorem deletionTorusSectionPartition_pos (L : SideLength) (S : Finset A)
    (anchor : A → Torus L) (f g : A → Torus L → ℝ) {r s M η : ℝ} {d : ℕ}
    (hs : 0 ≤ s) (hsr : s ≤ r)
    (hf₀ : ∀ a x, 0 ≤ f a x)
    (hg : DeletionGibbsUnaryBounds volume M (fun i (_ : Unit) ↦ g i))
    (hSupp : ∀ a x, g a x ≠ 0 → torusDistance L (anchor a) x ≤ 6 * r)
    (hEq : ∀ a ∉ S, g a = f a) (hM : 0 ≤ M)
    (hCap : ∀ a, (deletionTorusAnchorNeighbors L anchor (50 * r) a).card ≤ d)
    (hSmall : 0 < 1 - M * (((2 * d : ℕ) : ℝ) * (4 * Real.pi * s ^ 3)))
    (hη : M * (4 * Real.pi * s ^ 3) / (1 - M * (((2 * d : ℕ) : ℝ) * (4 * Real.pi * s ^ 3))) ≤ η)
    (hη₁ : η < 1) (u : A → Torus L)
    (hu : deletionCompleteGibbsWeight (fun x z ↦ torusDistance L x z ≤ s) f u ≠ 0) :
    0 < deletionSectionPartition (fun _ : A ↦ volume) S
      (deletionCompleteGibbsWeight (fun x z ↦ torusDistance L x z ≤ s) g) u := by
  classical
  let bad (x z : Torus L) := torusDistance L x z ≤ s
  let E := deletionTorusAnchorEdges L anchor r s
  have hW : deletionPositionGibbsWeight E g (fun x z ↦ if bad x z then 0 else 1) =
      deletionCompleteGibbsWeight bad g := by
    funext u
    unfold deletionCompleteGibbsWeight
    convert deletionPositionGibbsWeight_torusAnchorEdges L anchor g r s hSupp u using 2
    ext e
    simp
  have hAllowed : ∀ a b, a ≠ b → ¬ bad (u a) (u b) := by
    by_contra h
    exact hu (by rw [deletionCompleteGibbsWeight_eq_indicator, ite_eq_right h])
  have hFpos (a : A) : 0 < f a (u a) := by
    have h := hu
    rw [deletionCompleteGibbsWeight_eq_indicator, ite_eq_left hAllowed] at h
    exact lt_of_le_of_ne (hf₀ a (u a)) ((Finset.prod_ne_zero_iff.mp h a (Finset.mem_univ _)).symm)
  change 0 < deletionSectionPartition (fun _ : A ↦ volume) S (deletionCompleteGibbsWeight bad g) u
  rw [← hW]
  exact deletionPositionGibbsSectionPartition_pos volume S u E g bad
    (fun e he ↦ ((mem_deletionTorusAnchorEdges L anchor r s e).mp he).1)
    (measurableSet_le (continuous_torusDistance L).measurable measurable_const)
    (fun x z ↦ by dsimp [bad]; rw [torusDistance_comm L x z])
    (fun a ↦ hg.integrable a ()) (fun a ↦ hg.normalized a ()) (fun a ↦ hg.nonneg a ())
    hM (fun a ↦ hg.upper a ()) (by positivity)
    (fun z ↦ by simpa only [bad, deletionTorusExclusionBall, torusDistance_comm L]
      using volume_deletionTorusExclusionBall_le L z hs)
    (fun a _ ↦ card_deletionIncidentEdges_torusAnchorEdges_le_of_anchorCap L anchor
      (hs.trans hsr) hsr a (hCap a)) hSmall hη hη₁
    (fun e he _ _ ↦ hAllowed e.1 e.2 ((mem_deletionTorusAnchorEdges L anchor r s e).mp he).1)
    (fun a ha ↦ by rw [hEq a ha]; exact hFpos a)

/-- On a positive exterior of the base Gibbs law, all exposed positions
remain in their supported regions, and a bounded normalized tilt that
keeps those labels unchanged has a positive section partition. -/
theorem deletionTorusTiltSection_pos_ae
    (L : SideLength) (S : Finset A) (anchor : A → Torus L)
    (f g : A → Torus L → ℝ) {r s M η : ℝ} {d : ℕ}
    (hs : 0 ≤ s) (hsr : s ≤ r)
    (hf₀ : ∀ a x, 0 ≤ f a x)
    (hMeas : Measurable (deletionCompleteGibbsWeight (fun x z ↦ torusDistance L x z ≤ s) f))
    (hfSupp : ∀ a x, f a x ≠ 0 → torusDistance L (anchor a) x ≤ 6 * r)
    (hg : DeletionGibbsUnaryBounds volume M (fun i (_ : Unit) ↦ g i))
    (hgSupp : ∀ a x, g a x ≠ 0 → torusDistance L (anchor a) x ≤ 6 * r)
    (hEq : ∀ a ∉ S, g a = f a) (hM : 0 ≤ M)
    (hCap : ∀ a, (deletionTorusAnchorNeighbors L anchor (50 * r) a).card ≤ d)
    (hSmall : 0 < 1 - M * (((2 * d : ℕ) : ℝ) * (4 * Real.pi * s ^ 3)))
    (hη : M * (4 * Real.pi * s ^ 3) / (1 - M * (((2 * d : ℕ) : ℝ) * (4 * Real.pi * s ^ 3))) ≤ η)
    (hη₁ : η < 1) :
    let μS := Measure.pi (fun _ : S ↦ (volume : Measure (Torus L)))
    let μC := Measure.pi (fun _ : {a // a ∉ S} ↦ (volume : Measure (Torus L)))
    let split := splitConfinedGroups (fun _ : A ↦ Torus L) S
    let F := deletionCompleteGibbsWeight (fun x z ↦ torusDistance L x z ≤ s) f
    let G := deletionCompleteGibbsWeight (fun x z ↦ torusDistance L x z ≤ s) g
    ∀ᵐ y ∂deletionExteriorMeasure μC μS (F ∘ split.symm),
      (∀ a : {a // a ∉ S}, torusDistance L (anchor a) (y a) ≤ 6 * r) ∧
      0 < ∫ w, G (split.symm (y, w)) ∂μS := by
  intro μS μC split F G
  have hfNonneg (u : A → Torus L) : 0 ≤ F u := by
    change 0 ≤ deletionCompleteGibbsWeight _ f u
    rw [deletionCompleteGibbsWeight_eq_indicator]
    split
    · exact Finset.prod_nonneg fun a _ ↦ hf₀ a (u a)
    · exact le_rfl
  filter_upwards [deletionExteriorMeasure_ae_partition_pos μC μS (hMeas.comp split.symm.measurable)
    (fun p ↦ hfNonneg (split.symm p))] with y hy
  have hSome : ∃ w, F (split.symm (y, w)) ≠ 0 := by
    by_contra! h
    exact hy.ne' (by simp [h])
  obtain ⟨w, hw⟩ := hSome
  let u := split.symm (y, w)
  constructor
  · intro a
    have ha : u a = y a := by
      simp [u, split, splitConfinedGroups, MeasurableEquiv.prodComm, a.property]
    rw [← ha]
    have hNZ := hw
    change deletionCompleteGibbsWeight _ f u ≠ 0 at hNZ
    rw [deletionCompleteGibbsWeight_eq_indicator] at hNZ
    split at hNZ
    · exact hfSupp a (u a) (Finset.prod_ne_zero_iff.mp hNZ _ (Finset.mem_univ _))
    · exact (hNZ rfl).elim
  · have hPos := deletionTorusSectionPartition_pos L S anchor f g hs hsr hf₀ hg hgSupp
      hEq hM hCap hSmall hη hη₁ u hw
    unfold deletionSectionPartition at hPos
    simp only [deletionSectionUpdate_eq_split_symm, u, split, MeasurableEquiv.apply_symm_apply] at hPos
    exact hPos

end
end BoseEinstein
