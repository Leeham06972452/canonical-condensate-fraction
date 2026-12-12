import BoseEinstein.OpenArmSubperiodRelinkFactors

/-! # Relinking preserves the tested law at the same pin -/

namespace BoseEinstein

open MeasureTheory ProbabilityTheory OpenArmFreezeContext Set
open OAI.HardSphere OAI.HardSphere.Wiener

noncomputable section

variable (b : Box) (root : Fin b.particles) (x y : Torus b.side)
variable (r radius regularity clearance : ℝ) (anchorCap visitorCap : ℕ)

local notation "I" => Fin b.particles
local notation "Arm" => SubperiodSplitArm b
local notation "D" => subperiodSplitFreezeData b root x y r radius regularity clearance anchorCap visitorCap
local notation "Record" => OpenArmPhysicalFreezeRecord I (I × Fin 2) b.side
local notation "Vertex" => OpenArmSubperiodVertex I I

/-- A tested candidate sees the same frozen vertex comparisons whichever
surviving mark receives it, provided its endpoint is fixed. -/
theorem subperiodSplitArmPass_iff_surviving_label (z : SubperiodSplitRecord b root)
    (d : Record) (F : Finset I) (j k : RemainingArm F) (q : Arm × Torus b.side) :
    ((D).sampledLayout.context (z, d)).ArmPass F d j.val.1 j.val.2 q ↔
      ((D).sampledLayout.context (z, d)).ArmPass F d k.val.1 k.val.2 q := by
  classical
  let L := (D).layout
  let C := (D).sampledLayout.context (z, d)
  let vertices : Finset Vertex := L.exteriorVertices ∪ F.biUnion (fun i ↦
    Finset.univ.biUnion fun s ↦ L.armVertices i s (d i s).1.1)
  let pieces := openArmFrozenPieceIds L F d
  have hNot (a : RemainingArm F) (v : Vertex) (hv : v ∈ vertices) :
      L.markId a.val.1 a.val.2 ≠ v := by
    intro he
    subst v
    simp only [vertices, L, OpenArmSubperiodFreezeData.layout, Finset.mem_union,
      Finset.mem_map, Function.Embedding.inl_apply, reduceCtorEq, and_false, exists_false, false_or,
      Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton,
      Sum.inr.injEq, Prod.mk.injEq] at hv
    obtain ⟨i, hi, s, h, _⟩ := hv
    exact a.property (h ▸ hi)
  have hClose (v : Vertex) (hv : v ∈ vertices) :
      C.frozenVertexTooClose j.val.1 j.val.2 q v ↔ C.frozenVertexTooClose k.val.1 k.val.2 q v := by
    have hj := hNot j v hv
    have hk := hNot k v hv
    change (_ ∨ ((L.markId j.val.1 j.val.2 ≠ v ∧ L.markPhase = L.vertexPhase v) ∧ _)) ↔
      (_ ∨ ((L.markId k.val.1 k.val.2 ≠ v ∧ L.markPhase = L.vertexPhase v) ∧ _))
    exact or_congr Iff.rfl (and_congr (and_congr (iff_of_true hj hk) Iff.rfl) Iff.rfl)
  change (¬ C.initialArmBad q ∧ ¬ C.laterArmBad pieces vertices j.val.1 j.val.2 q) ↔
    (¬ C.initialArmBad q ∧ ¬ C.laterArmBad pieces vertices k.val.1 k.val.2 q)
  unfold OpenArmFreezeContext.laterArmBad
  exact and_congr Iff.rfl (not_congr (or_congr Iff.rfl (or_congr Iff.rfl
    (exists_congr fun v ↦ and_congr_right (hClose v)))))

variable (x' y' : Torus b.side)
variable (F : Finset (Fin b.particles)) (hRoot : root ∉ F)
variable (baseline : OpenArmPhysicalFreezeRecord (Fin b.particles) (Fin b.particles × Fin 2) b.side)
variable (fill : SubperiodSplitArm b)

/-- At a fixed frozen record, changing the other positions and moving the
candidate between surviving names preserves the unary section at its pin. -/
theorem subperiodSplitAllowed_eq_samePin (hLive : root ∉ F) (base : Record) (filler : Arm)
    (z : SubperiodSplitFrozenArray b root F) (j k : RemainingArm F)
    (hEnd : subperiodSplitMarkPosition b root x y z.1 j.val.1 j.val.2 =
      subperiodSplitMarkPosition b root x' y' z.1 k.val.1 k.val.2) :
    ((D).dynamicGeometry base).allowedArms Finset.univ F (D).markPosition filler z j =
      ((subperiodSplitFreezeData b root x' y' r radius regularity clearance anchorCap visitorCap
        |>.dynamicGeometry base)).allowedArms Finset.univ F
        (subperiodSplitMarkPosition b root x' y') filler z k := by
  let p := subperiodSplitMarkPosition b root x y z.1
  let p' := subperiodSplitMarkPosition b root x' y' z.1
  let d := splitArmRecord F p z.2 (fun _ ↦ filler)
  let d' := splitArmRecord F p' z.2 (fun _ ↦ filler)
  let C := subperiodSplitTestContext b root x y r radius regularity clearance anchorCap visitorCap z.1 d
  let C' := subperiodSplitTestContext b root x' y' r radius regularity clearance anchorCap visitorCap z.1 d'
  have hAgree (i : I) (hi : i ∈ F) : d i = d' i := by
    funext s
    have hi' : i ≠ root := fun he ↦ hLive (he ▸ hi)
    simp only [d, d', splitArmRecord, p, p',
      subperiodSplitMarkPosition_eq_of_ne_root b root x y x' y' z.1 hi' s]
  ext a
  change (j.val.1 ∈ Finset.univ → C.ArmPass F d j.val.1 j.val.2 (a, p j.val.1 j.val.2)) ↔
    (k.val.1 ∈ Finset.univ → C'.ArmPass F d' k.val.1 k.val.2 (a, p' k.val.1 k.val.2))
  simp only [Finset.mem_univ, true_implies]
  rw [show p j.val.1 j.val.2 = p' k.val.1 k.val.2 from hEnd]
  exact (subperiodSplitArmPass_iff_of_agree b root x y x' y' r radius regularity clearance anchorCap
    visitorCap z.1 d d' hLive hAgree j.val.1 j.val.2 _).trans
    (subperiodSplitArmPass_iff_surviving_label b root x' y' r radius regularity clearance anchorCap
      visitorCap z.1 d' F j k _)

variable (τ σ τ' σ' : Equiv.Perm (Fin b.particles))
variable (hFrozen : ∀ d i, i ∈ F →
  (subperiodCanonicalAssignment τ σ d).symm i = (subperiodCanonicalAssignment τ' σ' d).symm i)

include hRoot fill in
/-- The tested pinned arm law is attached to its physical anchor, side and
endpoint. Reassigning the free mark name leaves all its mass and path data unchanged. -/
theorem subperiodSplitTestedArmMeasure_relink (v : Interaction) (hr : 0 < r)
    (z : SubperiodSplitFrozenArray b root F) (j : RemainingArm F)
    (_hEnd : let k := subperiodRelinkRemainingArm τ σ τ' σ' F hFrozen j
      subperiodSplitMarkPosition b root x y z.1 j.val.1 j.val.2 =
        subperiodSplitMarkPosition b root x' y' z.1 k.val.1 k.val.2) :
    let k := subperiodRelinkRemainingArm τ σ τ' σ' F hFrozen j
    subperiodSplitTestedArmMeasure b root v τ σ F hr x y radius regularity clearance
        anchorCap visitorCap baseline Finset.univ fill z j =
      subperiodSplitTestedArmMeasure b root v τ' σ' F hr x' y' radius regularity clearance
        anchorCap visitorCap baseline Finset.univ fill z k := by
  intro k
  have hEndk : subperiodSplitMarkPosition b root x y z.1 j.val.1 j.val.2 =
      subperiodSplitMarkPosition b root x' y' z.1 k.val.1 k.val.2 := _hEnd
  have hTag : subperiodCanonicalAnchorTag τ' σ' k.val = subperiodCanonicalAnchorTag τ σ j.val :=
    subperiodCanonicalAnchorTag_relink τ σ τ' σ' j.val
  have hSide : k.val.2 = j.val.2 := rfl
  have hPins : subperiodSplitArmPins b root τ σ x y j.val z.1 =
      subperiodSplitArmPins b root τ' σ' x' y' k.val z.1 := by
    rw [subperiodSplitArmPins_eq_observed, subperiodSplitArmPins_eq_observed, hTag, hSide]
    rw [show subperiodSplitMarkPosition b root x y z.1 j.val.1 j.val.2 =
        subperiodSplitMarkPosition b root x' y' z.1 k.val.1 j.val.2 from hSide ▸ hEndk]
  have hKernel : subperiodSplitLiftedKernel b hr root τ σ x y j.val z.1 =
      subperiodSplitLiftedKernel b hr root τ' σ' x' y' k.val z.1 := by
    simp only [subperiodSplitLiftedKernel, Kernel.comap_apply, hTag, hPins]
  unfold subperiodSplitTestedArmMeasure
  rw [hKernel, subperiodSplitAllowed_eq_samePin b root x y r radius regularity clearance anchorCap visitorCap
    x' y' F hRoot baseline fill z j k hEndk]
  exact congrArg (fun f ↦ Measure.withDensity _ f)
    (funext fun a ↦ (subperiodSplitArmWeight_relink τ σ τ' σ' F hFrozen v r root z j a).symm)

end
end BoseEinstein
