import BoseEinstein.WarmTransportCrossedNamedRoot

/-! Removing the distinguished original name from the recorded key
leaves precisely one choice of a surviving free name. -/

namespace BoseEinstein

open OpenArmFreezeContext OAI.HardSphere
open scoped Classical

noncomputable section

set_option quotPrecheck false
set_option maxHeartbeats 1450000
set_option synthInstance.maxHeartbeats 150000

namespace WholePeriodCanonicalRawBranch

variable {b : Box} {T : Temperature} {k : ℕ} (p : WholePeriodCanonicalRawBranch b T k)

local notation "s" => WholePeriodCanonicalRawBranch.stitch p
local notation "t" => WholePeriodCanonicalRawBranch.tag p
local notation "F" => @OpenArmWholePeriodStitch.FreeRootTag.frozen b k s t
local notation "D" => WholePeriodCanonicalRawBranch.recorded p
local notation "Free" => CanonicalFreeMarks D

/-- The recorded data before one unselected and unfrozen name is
distinguished. -/
abbrev UnrootedKey (b : Box) := (Fin b.particles → Bool) × Finset (Fin b.particles) ×
  Finset (Fin b.particles) × Finset (Fin b.particles × Fin 2) × Finset (Fin b.particles) ×
  (Fin b.particles → Option (Fin b.particles)) × (Fin b.particles → Option (Fin b.particles))

def eraseRootKey {b : Box} (key : Key b) : UnrootedKey b := (key.1, key.2.2)

def unrootedKey : UnrootedKey b := eraseRootKey p.key

theorem warmTransportOriginalFreeMark_not_frozen (n : Free) :
    p.warmTransportOriginalFreeMark n ∉ F := by
  intro h
  have he : (s).first (p.warmTransportOriginalFreeMark n).val = n.val :=
    p.1.apply_symm_apply n.val
  exact n.property (he ▸ (s).mem_recordedNames_of_frozen (t) _ h)

/-- Choose the distinguished name after recording the freeze and
selection. Every name outside the recorded set is available. -/
def rerootFreeName (n : Free) : WholePeriodCanonicalRawBranch b T k :=
  ⟨p.1, p.2.1, p.2.2.1,
    ⟨F, (t).selection, p.warmTransportOriginalFreeMark n, p.warmTransportOriginalFreeMark_not_frozen n, by
      intro d
      let j : RemainingArm F := ⟨(p.warmTransportOriginalFreeMark n, d), p.warmTransportOriginalFreeMark_not_frozen n⟩
      change (t).selection j = false
      by_contra hn
      have h : (t).selection j = true := Bool.eq_true_of_ne_false hn
      have hRec := (s).mem_recordedNames_of_selected (t) j h
      change p.1 (p.1.symm n.val) ∈ D at hRec
      exact n.property ((p.1.apply_symm_apply n.val) ▸ hRec)⟩⟩

theorem unrootedKey_rerootFreeName (n : Free) : (p.rerootFreeName n).unrootedKey = p.unrootedKey := rfl

theorem key_root_rerootFreeName (n : Free) : (p.rerootFreeName n).key.2.1 = n.val :=
  p.1.apply_symm_apply n.val

theorem key_eq_of_unrootedKey_eq_and_root_eq {a c : Key b}
    (h : eraseRootKey a = eraseRootKey c) (hr : a.2.1 = c.2.1) : a = c :=
  Prod.ext (congrArg (fun x : UnrootedKey b ↦ x.1) h)
    (Prod.ext hr (congrArg (fun x : UnrootedKey b ↦ x.2) h))

end WholePeriodCanonicalRawBranch

variable (b : Box) (T : Temperature) (k : ℕ)

local notation "Raw" => WholePeriodCanonicalRawBranch b T k
local notation "Tag" => WholePeriodCanonicalRecordTag b T k
local notation "rep" => wholePeriodCanonicalRecordRepresentative b T k
local notation "forget" => WholePeriodCanonicalRawBranch.eraseRootKey
local notation "K" => WholePeriodCanonicalRawBranch.Key b
local notation "U" => WholePeriodCanonicalRawBranch.UnrootedKey b

abbrev WarmTransportUnrootedRecordTag :=
  Set.range (WholePeriodCanonicalRawBranch.unrootedKey : Raw → U)

local notation "Tag₀" => WarmTransportUnrootedRecordTag b T k

def warmTransportRecordTagEraseRoot (i : Tag) : Tag₀ :=
  ⟨forget i.val, by
    refine ⟨rep i, ?_⟩
    exact congrArg forget (wholePeriodCanonicalRecordRepresentative_key b T k i)⟩

/-- The original free names encoded by an unrooted recorded key. -/
abbrev WarmTransportUnrootedFreeNames (i : Tag₀) := CanonicalFreeMarks i.val.2.2.2.2.1

/-- The rooted recorded tags above an unrooted key are exactly its free
original names, with no additional multiplicity. -/
def warmTransportRecordTagRootFibreEquiv (i : Tag₀) :
    {j : Tag // warmTransportRecordTagEraseRoot b T k j = i} ≃ WarmTransportUnrootedFreeNames b T k i := by
  let p : Raw := i.property.choose
  have hp : p.unrootedKey = i.val := i.property.choose_spec
  have hD : p.recorded = i.val.2.2.2.2.1 :=
    congrArg (fun w : U ↦ w.2.2.2.2.1) hp
  have hName (j : Tag) : j.val.2.1 ∉ j.val.2.2.2.2.2.1 := by
    rw [← wholePeriodCanonicalRecordRepresentative_key b T k j]
    exact (rep j).stitch.rootName_not_mem_recordedNames (rep j).tag
  let f (j : {j : Tag // warmTransportRecordTagEraseRoot b T k j = i}) :
      WarmTransportUnrootedFreeNames b T k i :=
    ⟨j.val.val.2.1, by
      have hd : j.val.val.2.2.2.2.2.1 = i.val.2.2.2.2.1 :=
        congrArg (fun w : Tag₀ ↦ w.val.2.2.2.2.1) j.property
      exact hd ▸ hName j.val⟩
  let g (n : WarmTransportUnrootedFreeNames b T k i) :
      {j : Tag // warmTransportRecordTagEraseRoot b T k j = i} :=
    ⟨wholePeriodCanonicalRecordTag b T k (p.rerootFreeName ⟨n.val, hD.symm ▸ n.property⟩),
      Subtype.ext ((p.unrootedKey_rerootFreeName _).trans hp)⟩
  refine ⟨f, g, ?_, ?_⟩
  · intro j
    apply Subtype.ext
    apply Subtype.ext
    exact WholePeriodCanonicalRawBranch.key_eq_of_unrootedKey_eq_and_root_eq
      (((p.unrootedKey_rerootFreeName _).trans hp).trans (congrArg Subtype.val j.property).symm)
      (p.key_root_rerootFreeName _)
  · intro n
    exact Subtype.ext (p.key_root_rerootFreeName _)

/-- Sum all original root tags by first choosing their unrooted key and
then choosing the original free name. -/
theorem sum_warmTransportRecordTags_by_rootName {A : Type*} [AddCommMonoid A] (f : Tag → A) :
    (∑ j : Tag, f j) = ∑ i : Tag₀, ∑ n : WarmTransportUnrootedFreeNames b T k i,
      f ((warmTransportRecordTagRootFibreEquiv b T k i).symm n).val := by
  let e := Equiv.sigmaFiberEquiv (warmTransportRecordTagEraseRoot b T k)
  rw [← e.sum_comp f, Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro i _
  exact ((warmTransportRecordTagRootFibreEquiv b T k i).symm.sum_comp
    (fun j ↦ f j.val)).symm

end
end BoseEinstein
