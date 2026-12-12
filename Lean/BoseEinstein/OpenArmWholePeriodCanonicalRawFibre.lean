import BoseEinstein.OpenArmWholePeriodCanonicalRawMass

/-! Exact indexing of physical recorded whole-period fibres. -/

namespace BoseEinstein

open MeasureTheory Set OpenArmFreezeContext OAI.HardSphere
open scoped ENNReal Classical BigOperators

noncomputable section

set_option maxHeartbeats 1600000

namespace OpenArmWholePeriodStitch

variable {b : Box} {k : ℕ} (s : OpenArmWholePeriodStitch b k)

def frozenLegs (t : s.FreeRootTag) : Finset (Fin b.particles) := t.frozen.image Subtype.val

def selectedLegs (t : s.FreeRootTag) : Finset (Fin b.particles × Fin 2) :=
  (Finset.univ.filter (fun j : RemainingArm t.frozen ↦ t.selection j = true)).image (fun j ↦ (j.val.1.val, j.val.2))

theorem freeRootTag_eq_of_legs (t u : s.FreeRootTag)
    (hRoot : s.RootName t.root = s.RootName u.root)
    (hF : s.frozenLegs t = s.frozenLegs u) (hSel : s.selectedLegs t = s.selectedLegs u) : t = u := by
  have hR : t.root = u.root := Subtype.ext (s.first.injective hRoot)
  have hF' : t.frozen = u.frozen := Finset.image_injective Subtype.val_injective hF
  cases t with
  | mk F f root hFree hRoots =>
    cases u with
    | mk G g other hOther hOthers =>
      dsimp only at hF' hR
      subst G other
      have h (j : RemainingArm F) : ((j.val.1.val, j.val.2) ∈ s.selectedLegs ⟨F, f, root, hFree, hRoots⟩) ↔ f j = true := by
        constructor
        · intro hj
          obtain ⟨i, hi, he⟩ := Finset.mem_image.mp hj
          have hi' : i = j := Subtype.ext (Prod.ext (Subtype.ext (congrArg Prod.fst he))
            (congrArg (fun p : Fin b.particles × Fin 2 ↦ p.2) he))
          exact hi' ▸ (Finset.mem_filter.mp hi).2
        · intro hj
          exact Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩, rfl⟩
      have hg (j : RemainingArm F) : ((j.val.1.val, j.val.2) ∈ s.selectedLegs ⟨F, g, root, hOther, hOthers⟩) ↔ g j = true := by
        constructor
        · intro hj
          obtain ⟨i, hi, he⟩ := Finset.mem_image.mp hj
          have hi' : i = j := Subtype.ext (Prod.ext (Subtype.ext (congrArg Prod.fst he))
            (congrArg (fun p : Fin b.particles × Fin 2 ↦ p.2) he))
          exact hi' ▸ (Finset.mem_filter.mp hi).2
        · intro hj
          exact Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩, rfl⟩
      have hfg : f = g := funext fun j ↦ Bool.eq_iff_iff.mpr (by rw [← h j, ← hg j, hSel])
      subst g
      rfl

end OpenArmWholePeriodStitch

variable {b : Box} {T : Temperature} {k : ℕ}

namespace WholePeriodCanonicalRawBranch

local notation "Raw" => WholePeriodCanonicalRawBranch b T k
local notation "I" => Fin b.particles

/-- As raw finite addresses, a key retains the mark sample, distinguished
original name, physical active legs, frozen labels, selected arms and
both recorded anchor maps. -/
abbrev Key (b : Box) := (Fin b.particles → Bool) × Fin b.particles × Finset (Fin b.particles) ×
  Finset (Fin b.particles) × Finset (Fin b.particles × Fin 2) × Finset (Fin b.particles) ×
  (Fin b.particles → Option (Fin b.particles)) × (Fin b.particles → Option (Fin b.particles))

def recordedAnchor (D : Finset I) (a : Equiv.Perm I) (i : I) : Option I :=
  if i ∈ D then some (a.symm i) else none

def recorded (p : Raw) : Finset I := (p.stitch).recordedNames p.tag

abbrev Left (p : Raw) := CanonicalAssignmentFibre p.recorded p.1
abbrev Right (p : Raw) := CanonicalAssignmentFibre p.recorded p.2.1

def key (q : WholePeriodCanonicalRawBranch b T k) : Key b :=
  let sq := WholePeriodCanonicalRawBranch.stitch (b := b) (T := T) (k := k) q
  let tq := WholePeriodCanonicalRawBranch.tag (b := b) (T := T) (k := k) q
  let Dq := sq.recordedNames tq
  ⟨q.2.2.1, sq.RootName tq.root, sq.active, sq.frozenLegs tq, sq.selectedLegs tq,
    Dq, recordedAnchor Dq q.1, recordedAnchor Dq q.2.1⟩

def crossedStitch (p : Raw) (a : p.Left) (c : p.Right) : OpenArmWholePeriodStitch b k :=
  (p.stitch).canonicalFibreStitch p.recorded a c ((p.stitch).active_of_not_mem_recordedNames p.tag)

def crossedTag (p : Raw) (a : p.Left) (c : p.Right) : (p.crossedStitch a c).FreeRootTag :=
  (p.stitch).canonicalFibreFreeRootTag p.recorded p.tag ((p.stitch).active_of_not_mem_recordedNames p.tag)
    ((p.stitch).mem_recordedNames_of_frozen p.tag) ((p.stitch).mem_recordedNames_of_selected p.tag) a c

theorem rawFibre_stitch_eq (p : Raw) (a : p.Left) (c : p.Right) :
    p.crossedStitch a c = wholePeriodCanonicalStitch b T k a.val c.val p.2.2.1 := by
  let sq := wholePeriodCanonicalStitch b T k p.1 p.2.1 p.2.2.1
  have hFree : ∀ j ∉ p.recorded, p.1.symm j ∈ sq.active := (p.stitch).active_of_not_mem_recordedNames p.tag
  change sq.canonicalFibreStitch p.recorded a c hFree = _
  exact canonicalFibreStitch_eq_wholePeriodCanonicalStitch (T := T) (k := k) p.1 p.2.1 p.2.2.1 p.recorded hFree a c

/-- Canonical relinking as a map back to the original finite raw branch
index. Both independent assignments remain ordinary permutations. -/
def relink (p : Raw) (a : p.Left) (c : p.Right) : Raw :=
  ⟨a.val, c.val, p.2.2.1, p.rawFibre_stitch_eq a c ▸ p.crossedTag a c⟩

private theorem keyWithMark_congr {s₁ s₂ : OpenArmWholePeriodStitch b k} (h : s₁ = s₂) (t₁ : s₁.FreeRootTag)
    (m : I → Bool) :
    (⟨m, s₁.RootName t₁.root, s₁.active, s₁.frozenLegs t₁, s₁.selectedLegs t₁, s₁.recordedNames t₁,
      recordedAnchor (s₁.recordedNames t₁) s₁.first, recordedAnchor (s₁.recordedNames t₁) s₁.second⟩ : Key b) =
    let t₂ : s₂.FreeRootTag := h ▸ t₁
    ⟨m, s₂.RootName t₂.root, s₂.active, s₂.frozenLegs t₂, s₂.selectedLegs t₂, s₂.recordedNames t₂,
      recordedAnchor (s₂.recordedNames t₂) s₂.first, recordedAnchor (s₂.recordedNames t₂) s₂.second⟩ := by
  subst s₂
  rfl

private theorem recordedAnchor_eq_of_fibre {D₀ : Finset I} {e : Equiv.Perm I} (e' : CanonicalAssignmentFibre D₀ e) :
    recordedAnchor D₀ e'.val = recordedAnchor D₀ e := by
  funext i
  by_cases h : i ∈ D₀
  · simp only [recordedAnchor, h, ite_true, e'.property i h]
  · simp only [recordedAnchor, h, ite_false]

/-- The raw canonical relinking stays inside exactly the same recorded
key, including the original distinguished label and both anchor maps. -/
theorem key_relink (p : Raw) (a : p.Left) (c : p.Right) : (p.relink a c).key = p.key := by
  let s := p.stitch
  let t := p.tag
  let s' := p.crossedStitch a c
  let t' := p.crossedTag a c
  have hD : s'.recordedNames t' = p.recorded := by
    change (s.recordedLegs t).image a.val = (s.recordedLegs t).image s.first
    apply Finset.image_congr
    intro i hi
    have h := a.property (s.first i) (Finset.mem_image.mpr ⟨i, hi, rfl⟩)
    change a.val.symm (s.first i) = s.first.symm (s.first i) at h
    rw [Equiv.symm_apply_apply] at h
    exact ((Equiv.symm_apply_eq a.val).mp h).symm
  have hName : s'.RootName t'.root = s.RootName t.root := a.val.apply_symm_apply _
  have hK := keyWithMark_congr (p.rawFibre_stitch_eq a c) t' p.2.2.1
  change _ = (p.relink a c).key at hK
  rw [← hK]
  unfold key
  erw [hName, hD, recordedAnchor_eq_of_fibre a, recordedAnchor_eq_of_fibre c]
  rfl

private theorem eq_of_key_eq_of_perms_eq (p₀ p₁ : Raw) (hKey : p₀.key = p₁.key)
    (ha : p₀.1 = p₁.1) (hc : p₀.2.1 = p₁.2.1) : p₀ = p₁ := by
  rcases p₀ with ⟨x, y, m, t₀⟩
  rcases p₁ with ⟨x', y', m', t₁⟩
  dsimp only at ha hc
  subst x' y'
  have hm : m = m' := congrArg (fun K : Key b ↦ K.1) hKey
  subst m'
  let s₀ := wholePeriodCanonicalStitch b T k x y m
  have hName : s₀.RootName t₀.root = s₀.RootName t₁.root := congrArg (fun K : Key b ↦ K.2.1) hKey
  have hF : s₀.frozenLegs t₀ = s₀.frozenLegs t₁ := congrArg (fun K : Key b ↦ K.2.2.2.1) hKey
  have hSel : s₀.selectedLegs t₀ = s₀.selectedLegs t₁ := congrArg (fun K : Key b ↦ K.2.2.2.2.1) hKey
  rw [s₀.freeRootTag_eq_of_legs t₀ t₁ hName hF hSel]

/-- The entire raw key fibre is the product of the two independent
canonical assignment fibres, with no extra multiplicity. -/
def keyFibreEquiv (p : Raw) : p.Left × p.Right ≃
    {q : Raw // q.key = p.key} := by
  let E (ac : p.Left × p.Right) : {q : Raw // q.key = p.key} :=
    ⟨p.relink ac.1 ac.2, p.key_relink ac.1 ac.2⟩
  refine Equiv.ofBijective E ⟨?_, ?_⟩
  · intro ac ac' h
    have he : p.relink ac.1 ac.2 = p.relink ac'.1 ac'.2 := congrArg Subtype.val h
    exact Prod.ext (Subtype.ext (congrArg (fun q : Raw ↦ q.1) he))
      (Subtype.ext (congrArg (fun q : Raw ↦ q.2.1) he))
  · intro u
    let q := u.val
    have hK : q.key = p.key := u.property
    have hD : q.recorded = p.recorded := congrArg (fun K : Key b ↦ K.2.2.2.2.2.1) hK
    have ha (i : I) (hi : i ∈ p.recorded) : q.1.symm i = p.1.symm i := by
      have h : recordedAnchor q.recorded q.1 i = recordedAnchor p.recorded p.1 i :=
        congrArg (fun K : Key b ↦ K.2.2.2.2.2.2.1 i) hK
      rw [hD] at h
      exact Option.some.inj (by simpa only [recordedAnchor, hi, ite_true] using h)
    have hc (i : I) (hi : i ∈ p.recorded) : q.2.1.symm i = p.2.1.symm i := by
      have h : recordedAnchor q.recorded q.2.1 i = recordedAnchor p.recorded p.2.1 i :=
        congrArg (fun K : Key b ↦ K.2.2.2.2.2.2.2 i) hK
      rw [hD] at h
      exact Option.some.inj (by simpa only [recordedAnchor, hi, ite_true] using h)
    let a₀ : p.Left := ⟨q.1, ha⟩
    let c₀ : p.Right := ⟨q.2.1, hc⟩
    exact ⟨(a₀, c₀), Subtype.ext (eq_of_key_eq_of_perms_eq _ _ ((p.key_relink a₀ c₀).trans hK.symm) rfl rfl)⟩

theorem keyFibreEquiv_val (p : Raw) (ac : p.Left × p.Right) :
    (p.keyFibreEquiv ac).val = p.relink ac.1 ac.2 := rfl

end WholePeriodCanonicalRawBranch

end
end BoseEinstein
