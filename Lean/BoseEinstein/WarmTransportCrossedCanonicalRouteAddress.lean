import BoseEinstein.WarmTransportCrossedCanonicalReadout

/-! The route matching in the full canonical remainder coordinates. -/

namespace BoseEinstein.WholePeriodCanonicalRawBranch

open MeasureTheory Set OpenArmFreezeContext OAI.HardSphere
open scoped Classical

open private deletionRouteRotate deletionRouteRotate_start from BoseEinstein.DeletionTransportRouteComplement

noncomputable section

set_option quotPrecheck false
set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 170000

variable {b : Box} {T : Temperature} {k m : ℕ} (p : WholePeriodCanonicalRawBranch b T k)

local notation "D" => WholePeriodCanonicalRawBranch.recorded p
local notation "In" => CanonicalAvailableAnchors D p.1
local notation "Out" => CanonicalAvailableAnchors D p.2.1
local notation "Names" => CanonicalFreeMarks D ≃ In
local notation "rootName" => WholePeriodCanonicalRawBranch.warmTransportOriginalFreeRoot p
local notation "s" => WholePeriodCanonicalRawBranch.stitch p
local notation "t" => WholePeriodCanonicalRawBranch.tag p
local notation "root" => @OpenArmWholePeriodStitch.FreeRootTag.root b k s t
local notation "base[" cross "]" => WholePeriodCanonicalRawBranch.warmTransportCrossedOrbitRepresentative p cross
local notation "st[" cross "]" => WholePeriodCanonicalRawBranch.crossedStitch p (base[cross]).1 (base[cross]).2
local notation "seam[" cross "]" => WholePeriodCanonicalRawBranch.warmTransportCrossedSeam p
  (base[cross]).1 (base[cross]).2
local notation "idx[" cross "," n "]" => WholePeriodCanonicalRawBranch.warmTransportCrossedCanonicalExposedIndex p cross n
local notation "dom" => (s).RootRemovedExposed root

private theorem warmTransportCrossedCanonicalFreeName_ne_rootName (u : dom)
    (i : Fin b.particles) (hi : u.val.val = (true, i)) (hFree : p.1 i ∉ D) :
    (⟨p.1 i, hFree⟩ : CanonicalFreeMarks D) ≠ rootName := by
  intro h
  apply u.property
  apply Subtype.ext
  have hName : p.1 i = p.1 (root).val := congrArg Subtype.val h
  exact hi.trans (congrArg (Prod.mk true) (p.1.injective hName))

theorem warmTransportCrossedCanonicalExposedIndex_ne_deleted (cross : In ≃ Out) (n : Names)
    (u : dom) : idx[cross,n] u ≠ seam[cross] (n rootName) := by
  rcases h : u.val.val with ⟨d, i⟩
  cases d
  · intro he
    have hIndex := p.warmTransportCrossedCanonicalExposedIndex_phaseOne cross n u i h
    have hSeam : (seam[cross] (n rootName)).val = (true, (n rootName).val) := rfl
    have hBad := hIndex.symm.trans ((congrArg Subtype.val he).trans hSeam)
    exact Bool.noConfusion (congrArg Prod.fst hBad)
  · by_cases hRecorded : p.1 i ∈ D
    · intro he
      have hIndex := p.warmTransportCrossedCanonicalExposedIndex_recorded cross n u i h hRecorded
      have hSeam : (seam[cross] (n rootName)).val = (true, (n rootName).val) := rfl
      have hBad : i = (n rootName).val :=
        congrArg Prod.snd (hIndex.symm.trans ((congrArg Subtype.val he).trans hSeam))
      exact (n rootName).property (hBad ▸ hRecorded)
    · rw [p.warmTransportCrossedCanonicalExposedIndex_free cross n u i h hRecorded]
      exact fun he ↦ p.warmTransportCrossedCanonicalFreeName_ne_rootName u i h hRecorded
        (n.injective ((seam[cross]).injective he))

private theorem warmTransportCrossedCanonicalRouteSeam_complement_val (cross : In ≃ Out)
    (route : Fin (m + 1) ↪ In) (j : {i : In // i ≠ route 0}) :
    (deletionRouteComplementEquiv (route.trans seam[cross])
      ⟨seam[cross] j.val, fun h ↦ j.property ((seam[cross]).injective h)⟩).val =
      seam[cross] (deletionRouteRotate route j.val) := by
  let f := route.trans seam[cross]
  by_cases hRoute : j.val ∈ range route
  · obtain ⟨a, ha⟩ := hRoute
    have hNe : a ≠ 0 := fun h ↦ j.property (ha.symm.trans (congrArg route h))
    obtain ⟨l, hl⟩ := Fin.exists_succAbove_eq hNe
    have hSucc : route l.succ = j.val := by simpa only [Fin.succAbove_zero] using (congrArg route hl).trans ha
    have hj : (⟨route l.succ, fun h ↦ l.succ_ne_zero (route.injective h)⟩ : {i : In // i ≠ route 0}) = j :=
      Subtype.ext hSucc
    subst j
    exact (deletionRouteComplementEquiv_succ f l).trans
      (congrArg seam[cross] (deletionRouteComplementEquiv_succ route l)).symm
  · have hOff : seam[cross] j.val ∉ range f := by
      rintro ⟨i, hi⟩
      exact hRoute ⟨i, (seam[cross]).injective hi⟩
    exact (deletionRouteComplementEquiv_exterior f _ hOff).trans
      (congrArg seam[cross] (deletionRouteComplementEquiv_exterior route _ hRoute)).symm

/-- Pairing the original assignments by the route moves every retained
free seam along its corresponding slot and fixes the recorded addresses. -/
theorem warmTransportCrossedCanonicalExposedIndex_routeComplement (cross : In ≃ Out)
    (route : Fin (m + 1) ↪ In) (n : Names) (hn : n rootName = route 0) (u : dom) :
    let n' := n.trans (deletionRouteRotate route)
    let h₀ : idx[cross,n] u ≠ seam[cross] (route 0) := hn ▸ p.warmTransportCrossedCanonicalExposedIndex_ne_deleted cross n u
    let h₁ : n' rootName = route (Fin.last m) := (congrArg (deletionRouteRotate route) hn).trans
      (deletionRouteRotate_start route)
    let h₂ : idx[cross,n'] u ≠ seam[cross] (route (Fin.last m)) :=
      h₁ ▸ p.warmTransportCrossedCanonicalExposedIndex_ne_deleted cross n' u
    deletionRouteComplementEquiv (route.trans seam[cross]) ⟨idx[cross,n] u, h₀⟩ = ⟨idx[cross,n'] u, h₂⟩ := by
  intro n' h₀ h₁ h₂
  apply Subtype.ext
  let f := route.trans seam[cross]
  have hOff (h : idx[cross,n] u ∉ range f) (he : idx[cross,n] u = idx[cross,n'] u) : _ :=
    (deletionRouteComplementEquiv_exterior f _ h).trans he
  rcases h : u.val.val with ⟨d, i⟩
  cases d
  · have hIndex := p.warmTransportCrossedCanonicalExposedIndex_phaseOne cross n u i h
    have hIndex' := p.warmTransportCrossedCanonicalExposedIndex_phaseOne cross n' u i h
    apply hOff _ (Subtype.ext (hIndex.trans hIndex'.symm))
    rintro ⟨j, hj⟩
    have he : (true, (route j).val) = (false, i) := (congrArg Subtype.val hj).trans hIndex
    exact Bool.noConfusion (congrArg Prod.fst he)
  · by_cases hRecorded : p.1 i ∈ D
    · have hIndex := p.warmTransportCrossedCanonicalExposedIndex_recorded cross n u i h hRecorded
      have hIndex' := p.warmTransportCrossedCanonicalExposedIndex_recorded cross n' u i h hRecorded
      apply hOff _ (Subtype.ext (hIndex.trans hIndex'.symm))
      rintro ⟨j, hj⟩
      have he : (true, (route j).val) = (true, i) := (congrArg Subtype.val hj).trans hIndex
      have hBad : i = (route j).val := (congrArg Prod.snd he).symm
      exact (route j).property (hBad ▸ hRecorded)
    · let name : CanonicalFreeMarks D := ⟨p.1 i, hRecorded⟩
      let j : {i : In // i ≠ route 0} := ⟨n name, fun h' ↦
        p.warmTransportCrossedCanonicalFreeName_ne_rootName u i h hRecorded (n.injective (h'.trans hn.symm))⟩
      have hIndex := p.warmTransportCrossedCanonicalExposedIndex_free cross n u i h hRecorded
      have hIndex' := p.warmTransportCrossedCanonicalExposedIndex_free cross n' u i h hRecorded
      have hInput : (⟨idx[cross,n] u, h₀⟩ : {i // i ≠ f 0}) =
        ⟨seam[cross] j.val, fun h' ↦ j.property ((seam[cross]).injective h')⟩ := Subtype.ext hIndex
      erw [hInput]
      exact (p.warmTransportCrossedCanonicalRouteSeam_complement_val cross route j).trans hIndex'.symm

end
end BoseEinstein.WholePeriodCanonicalRawBranch
