import BoseEinstein.DeletionTransportCanonicalRouteComparison

/-! # Reindex the retained coordinates without changing any canonical names -/

namespace BoseEinstein

open MeasureTheory Set OpenArmFreezeContext
open scoped ENNReal Classical

noncomputable section

variable {A B : Type*} (b : Box) (t : SubperiodRemainderTag b)

local notation "Pos" => Torus b.side
local notation "Obs" => SubperiodFrozenMarkExterior b t.frozen
local notation "D" => subperiodSplitRecordedMarkSet b t.frozen t.selection
local notation "Left" => CanonicalAvailableAnchors D t.leftAssignment
local notation "Free" => CanonicalFreeMarks D
local notation "Fixed" => CanonicalSubperiodRecordedLiveMark b t.frozen t.selection
local notation "root" => canonicalSubperiodFreeRoot b t
local notation "emb[" e "," k "]" => Function.Embedding.trans (Equiv.toEmbedding e) k

private theorem range_reindexEmb (e : B ≃ A) (k : A ↪ Left) :
    Set.range emb[e, k] = Set.range k := by
  ext a
  constructor
  · rintro ⟨i, hi⟩
    exact ⟨e i, hi⟩
  · rintro ⟨i, hi⟩
    exact ⟨e.symm i, (congrArg k (e.apply_symm_apply i)).trans hi⟩

/-- Reindexing the retained labels leaves the exposed positions the same. -/
def deletionCanonicalReindexHeld (e : B ≃ A) (k : A ↪ Left)
    (held : {j : Left // j ∉ Set.range k} → Pos) :
    {j : Left // j ∉ Set.range emb[e, k]} → Pos :=
  fun j ↦ held ⟨j.val, fun h ↦ j.property ((congrArg (fun S : Set Left ↦ j.val ∈ S)
    (range_reindexEmb b t e k)).mpr h)⟩

set_option maxHeartbeats 1000000 in
/-- The canonical named readout is unchanged on an equivalent index set of
retained marks. The removed mark and all held positions follow their
physical pair labels. -/
theorem deletionCanonicalNamedRouteReadout_reindex
    (e : B ≃ A) (k : A ↪ Left) (a : B) (held : {i : Left // i ∉ Set.range k} → Pos)
    (z : Obs) (fixed : Fixed → Pos) (n : {i : Free // i ≠ root} ≃ {i : Left // i ≠ k (e a)})
    (u : B → Pos) :
    deletionCanonicalNamedRouteReadout b t k (e a) held z fixed n (u ∘ e.symm) =
      deletionCanonicalNamedRouteReadout b t emb[e, k] a
        (deletionCanonicalReindexHeld b t e k held) z fixed n u := by
  unfold deletionCanonicalNamedRouteReadout
  apply congrArg (fun x ↦ canonicalSubperiodReadoutDeletedPair b t (k (e a)) n (z, fixed, x))
  funext p
  let k' := emb[e, k]
  let held' := deletionCanonicalReindexHeld b t e k held
  let uA := deletionRetainedRemainder (e a) (u ∘ e.symm)
  let uB := deletionRetainedRemainder a u
  change deletionAmbientRemainder k (e a) held uA p = deletionAmbientRemainder k' a held' uB p
  by_cases hp : p.val ∈ Set.range k'
  · obtain ⟨i, hi⟩ := hp
    have hne : i ≠ a := fun h ↦ p.property (hi.symm.trans (congrArg k' h))
    have hne' : e i ≠ e a := fun h ↦ hne (e.injective h)
    have hs : (⟨k' i, fun h ↦ hne (k'.injective h)⟩ : {x : Left // x ≠ k (e a)}) = p :=
      Subtype.ext hi
    have hA := deletionAmbientRemainder_apply_emb k (e a) held uA ⟨e i, hne'⟩
    have hB := deletionAmbientRemainder_apply_emb k' a held' uB ⟨i, hne⟩
    have hu : uA ⟨e i, hne'⟩ = uB ⟨i, hne⟩ := congrArg u (e.symm_apply_apply i)
    exact (congrArg (deletionAmbientRemainder k (e a) held uA) hs.symm).trans
      (hA.trans (hu.trans (hB.symm.trans (congrArg (deletionAmbientRemainder k' a held' uB) hs))))
  · have hp' : p.val ∉ Set.range k :=
      fun h ↦ hp ((congrArg (fun S : Set Left ↦ p.val ∈ S) (range_reindexEmb b t e k)).mpr h)
    exact (deletionAmbientRemainder_apply_held k (e a) held uA p hp').trans
      (deletionAmbientRemainder_apply_held k' a held' uB p hp).symm

/-- The signed uniform-name route law is invariant under a measurable
relabeling of retained position coordinates. -/
theorem deletionCanonicalUniformRouteLaw_reindex
    (e : B ≃ A) (k : A ↪ Left) (a : B) (held : {i : Left // i ∉ Set.range k} → Pos)
    (z : Obs) (fixed : Fixed → Pos) (P : Measure (B → Pos)) [IsFiniteMeasure P] :
    deletionCanonicalUniformRouteLaw b t k (e a) held z fixed (P.map (fun u ↦ u ∘ e.symm)) =
      deletionCanonicalUniformRouteLaw b t emb[e, k] a (deletionCanonicalReindexHeld b t e k held) z fixed P := by
  let f (u : B → Pos) : A → Pos := u ∘ e.symm
  have hf : Measurable f := Measurable.of_eval fun i ↦ measurable_pi_apply (e.symm i)
  unfold deletionCanonicalUniformRouteLaw
  congr 1
  apply Finset.sum_congr rfl
  intro n _
  apply Measure.toSignedMeasure_congr
  rw [Measure.map_map (measurable_deletionCanonicalNamedRouteReadout b t k (e a) held z fixed n) hf]
  exact congrArg (fun g ↦ P.map g) (funext (deletionCanonicalNamedRouteReadout_reindex b t e k a held z fixed n))

end
end BoseEinstein
