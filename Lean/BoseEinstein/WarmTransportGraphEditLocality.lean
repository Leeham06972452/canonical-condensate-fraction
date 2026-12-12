import BoseEinstein.WarmTransportGraphEditFrozenHistory
import BoseEinstein.OpenArmWholePeriodOpenRootFactorization

/-! A surviving arm sees only its own moving endpoint in a free-position edit. -/

namespace BoseEinstein.OpenArmWholePeriodStitch

open MeasureTheory Set OpenArmFreezeContext OAI.HardSphere
open scoped Classical ENNReal

open private rootExposedVertex_injective from BoseEinstein.OpenArmWholePeriodTaggedRemainderCoordinates

noncomputable section

variable {b : Box} {k : ℕ} (s : OpenArmWholePeriodStitch b k)

private theorem warmSeamEditExposed_override (G H : Finset s.Active) (hSub : H ⊆ G)
    (x y : G → Torus b.side) (hAgree : ∀ i : G, i.val ∉ H → x i = y i) (z : s.ExposedArray) :
    s.warmSeamEditExposed H (fun i ↦ x ⟨i.val, hSub i.property⟩) (s.warmSeamEditExposed G y z) =
      s.warmSeamEditExposed G x z := by
  funext j
  by_cases h : ∃ i : G, s.rootExposedVertex i.val = j
  · obtain ⟨i, rfl⟩ := h
    rw [s.warmSeamEditExposed_at_mark G x z i]
    by_cases hi : i.val ∈ H
    · exact s.warmSeamEditExposed_at_mark H (fun i ↦ x ⟨i.val, hSub i.property⟩)
        (s.warmSeamEditExposed G y z) ⟨i.val, hi⟩
    · have hOff (l : H) : s.rootExposedVertex l.val ≠ s.rootExposedVertex i.val := by
        intro hL
        have he : l.val = i.val := rootExposedVertex_injective s hL
        exact hi (he ▸ l.property)
      rw [s.warmSeamEditExposed_off_marks H _ _ _ hOff,
        s.warmSeamEditExposed_at_mark G y z i, hAgree i hi]
  · have hG (i : G) : s.rootExposedVertex i.val ≠ j := fun hi ↦ h ⟨i, hi⟩
    rw [s.warmSeamEditExposed_off_marks H _ _ _ (fun i ↦ hG ⟨i.val, hSub i.property⟩),
      s.warmSeamEditExposed_off_marks G y z j hG, s.warmSeamEditExposed_off_marks G x z j hG]

variable (t : s.FreeRootTag)

local notation "Z" => s.OpenRootFreezeRecord t.root t.frozen

set_option maxHeartbeats 600000 in
/-- A second edit on a subset of free names replaces just those
positions in an earlier edit. -/
theorem warmTransportEditRemainder_override (G H : Finset s.Active) (hSub : H ⊆ G) (hRoot : t.root ∉ G)
    (x y : G → Torus b.side) (hAgree : ∀ i : G, i.val ∉ H → x i = y i) (z : Z) :
    s.warmTransportEditRemainder t H (fun i ↦ x ⟨i.val, hSub i.property⟩) (s.warmTransportEditRemainder t G y z) =
      s.warmTransportEditRemainder t G x z := by
  apply Prod.ext
  · apply Prod.ext
    · let e := s.splitRootExposed t.root
      have hRootH : t.root ∉ H := fun h ↦ hRoot (hSub h)
      have h : e.symm (0, (s.warmTransportEditRemainder t H (fun i ↦ x ⟨i.val, hSub i.property⟩)
          (s.warmTransportEditRemainder t G y z)).1.1) = e.symm (0, (s.warmTransportEditRemainder t G x z).1.1) := by
        dsimp only [e]
        rw [s.insertRootExposed_warmTransportEditRemainder t H _ hRootH,
          s.insertRootExposed_warmTransportEditRemainder t G y hRoot,
          s.insertRootExposed_warmTransportEditRemainder t G x hRoot,
          warmSeamEditExposed_override s G H hSub x y hAgree]
      have h' := e.symm.injective h
      have hSecond := congrArg Prod.snd h'
      exact hSecond
    · rfl
  · rfl

theorem openRootOneArmHeat_warmTransportEditRemainder_of_notMem
    (G : Finset s.Active) (hRoot : t.root ∉ G) (x : G → Torus b.side)
    (ξ ζ : Torus b.side) (z : Z) (j : s.Active × Fin 2) (hj : j.1 ∉ G) :
    s.openRootOneArmHeat t ξ ζ (s.warmTransportEditRemainder t G x z) j = s.openRootOneArmHeat t ξ ζ z j := by
  let a := s.freezeArmIndex j
  let w := if a.2 then ζ else ξ
  let p := (s.splitRootExposed t.root).symm (w, z.1.1)
  unfold openRootOneArmHeat openRootArmPins
  rw [s.insertRootExposed_warmTransportEditRemainder t G x hRoot]
  have hPins : s.freezePins a (s.warmSeamEditExposed G x p) = s.freezePins a p :=
    s.freezePins_warmSeamEditExposed_of_notMem G x p a hj
  have hEnds : s.armEndpoints (s.warmSeamEditExposed G x p) a = s.armEndpoints p a := by
    unfold freezePins at hPins
    by_cases h : a.2 = true
    · simpa only [ite_eq_left h] using hPins
    · simpa only [ite_eq_right h, Prod.swap_inj] using hPins
  exact congrArg _ hEnds

private theorem warmTransportEditRemainder_apply_eq_of_agree_at {Y : Type*}
    (G : Finset s.Active) (hRoot : t.root ∉ G) (x y : G → Torus b.side) (z : Z) (i : s.Active)
    (f : Z → Y)
    (hLocal : ∀ (H : Finset s.Active) (hSub : H ⊆ G) (_ : i ∉ H),
      f (s.warmTransportEditRemainder t H (fun j ↦ x ⟨j.val, hSub j.property⟩)
        (s.warmTransportEditRemainder t G y z)) = f (s.warmTransportEditRemainder t G y z))
    (hSame : ∀ hi : i ∈ G, x ⟨i, hi⟩ = y ⟨i, hi⟩) :
    f (s.warmTransportEditRemainder t G x z) = f (s.warmTransportEditRemainder t G y z) := by
  let H := G.erase i
  have hSub : H ⊆ G := Finset.erase_subset _ _
  have hAgree (j : G) (hj : j.val ∉ H) : x j = y j := by
    have he : j.val = i := by
      by_contra h
      exact hj (Finset.mem_erase.mpr ⟨h, j.property⟩)
    have hi : i ∈ G := he ▸ j.property
    have hjEq : j = (⟨i, hi⟩ : G) := Subtype.ext he
    rw [hjEq]
    exact hSame hi
  rw [← s.warmTransportEditRemainder_override t G H hSub hRoot x y hAgree z]
  exact hLocal H hSub (Finset.notMem_erase _ _)

theorem openRootOneArmHeat_warmTransportEditRemainder_congr
    (G : Finset s.Active) (hRoot : t.root ∉ G) (x y : G → Torus b.side)
    (ξ ζ : Torus b.side) (z : Z) (j : s.Active × Fin 2)
    (hSame : ∀ hj : j.1 ∈ G, x ⟨j.1, hj⟩ = y ⟨j.1, hj⟩) :
    s.openRootOneArmHeat t ξ ζ (s.warmTransportEditRemainder t G x z) j =
      s.openRootOneArmHeat t ξ ζ (s.warmTransportEditRemainder t G y z) j := by
  apply warmTransportEditRemainder_apply_eq_of_agree_at s t G hRoot x y z j.1
    (fun p ↦ s.openRootOneArmHeat t ξ ζ p j) _ hSame
  intro H hSub hOff
  exact s.openRootOneArmHeat_warmTransportEditRemainder_of_notMem t H (fun h ↦ hRoot (hSub h))
    (fun i ↦ x ⟨i.val, hSub i.property⟩) ξ ζ (s.warmTransportEditRemainder t G y z) j hOff

variable [Fintype s.Exterior] (v : Interaction) (r reg clearance : ℝ) (cap visitors : ℕ) (fill : s.FreezeArm)

/-- Once the proposed position at an arm's own mark is fixed, the
actual tested kernel is independent of the other moving positions. -/
theorem openRootTestedArmKernel_warmTransportEditRemainder_congr
    (G : Finset s.Active) (hRoot : t.root ∉ G) (hFrozen : Disjoint G t.frozen)
    (x y : G → Torus b.side) (ξ ζ : Torus b.side) (z : Z) (j : RemainingArm t.frozen)
    (hSame : ∀ hj : j.val.1 ∈ G, x ⟨j.val.1, hj⟩ = y ⟨j.val.1, hj⟩) :
    let K := s.openRootTestedArmKernel t.root v ξ ζ r reg clearance cap visitors t.frozen fill j
    K (s.warmTransportEditRemainder t G x z) = K (s.warmTransportEditRemainder t G y z) := by
  intro K
  apply warmTransportEditRemainder_apply_eq_of_agree_at s t G hRoot x y z j.val.1 K _ hSame
  intro H hSub hOff
  exact s.openRootTestedArmKernel_warmSeamEditRecord t H (fun i ↦ x ⟨i.val, hSub i.property⟩)
    (fun h ↦ hRoot (hSub h)) ξ ζ r reg clearance cap visitors fill v (Finset.disjoint_of_subset_left hSub hFrozen)
    (s.warmTransportEditRemainder t G y z) j hOff

end
end BoseEinstein.OpenArmWholePeriodStitch
