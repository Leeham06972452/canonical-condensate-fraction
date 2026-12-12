import BoseEinstein.OpenArmWholePeriodCutoffBranchMeasure
import BoseEinstein.OpenArmCanonicalFrozenMarkPrior

/-! # Deleting the root from physical whole-period freeze coordinates -/

namespace BoseEinstein.OpenArmWholePeriodStitch

open MeasureTheory ProbabilityTheory Set MarkedSegment OpenArmFreezeContext OAI.HardSphere
open scoped ENNReal Classical

open private armStart armEnd armVertex armOffset exteriorStart exteriorEnd
  from BoseEinstein.OpenArmWholePeriodStitchFibres
open private wholePeriodPieceSlot_mem_armRange wholePeriodPieceSlot_phaseZero_outside_of_ne_center
  from BoseEinstein.MarkedSegmentWholePeriodExtraction
open private exteriorHeat exteriorLiftOne exteriorLiftOne_apply from BoseEinstein.OpenArmWholePeriodExteriorLifts

noncomputable section

variable {b : Box} {k : ℕ} (s : OpenArmWholePeriodStitch b k)

/-- The single exposed phase-zero vertex at an eligible name. -/
def rootExposedVertex (root : s.Active) : s.Exposed :=
  ⟨(true, root.val), by
    change (true, root.val) ∉ Set.range (wholePeriodArmJointAddress s.closure k s.Active)
    simpa only [wholePeriodPieceSlot_center] using
      (wholePeriodBoundary_not_mem_armJointRange s.eligible root (Or.inr (Or.inl rfl)))⟩

abbrev RootRemovedExposed (root : s.Active) := {j : s.Exposed // j ≠ s.rootExposedVertex root}

/-- Separate the distinguished position from all other exposed vertices. -/
def splitRootExposed (root : s.Active) :
    s.ExposedArray ≃ᵐ Torus b.side × (s.RootRemovedExposed root → Torus b.side) :=
  letI : Unique {j : s.Exposed // j = s.rootExposedVertex root} :=
    ⟨⟨⟨s.rootExposedVertex root, rfl⟩⟩, fun j ↦ Subtype.ext j.property⟩
  (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : s.Exposed ↦ Torus b.side) (· = s.rootExposedVertex root)).trans
    ((MeasurableEquiv.funUnique _ (Torus b.side)).prodCongr (MeasurableEquiv.refl _))

@[simp] theorem splitRootExposed_root (root : s.Active) (z : s.ExposedArray) :
    (s.splitRootExposed root z).1 = z (s.rootExposedVertex root) := rfl

@[simp] theorem splitRootExposed_other (root : s.Active) (z : s.ExposedArray) (j : s.RootRemovedExposed root) :
    (s.splitRootExposed root z).2 j = z j.val := rfl

@[simp] theorem insertRootExposed_root (root : s.Active) (x : Torus b.side)
    (z : s.RootRemovedExposed root → Torus b.side) :
    (s.splitRootExposed root).symm (x, z) (s.rootExposedVertex root) = x := by
  change (s.splitRootExposed root ((s.splitRootExposed root).symm (x, z))).1 = x
  rw [MeasurableEquiv.apply_symm_apply]

@[simp] theorem insertRootExposed_other (root : s.Active) (x : Torus b.side)
    (z : s.RootRemovedExposed root → Torus b.side) (j : s.RootRemovedExposed root) :
    (s.splitRootExposed root).symm (x, z) j.val = z j := by
  change (s.splitRootExposed root ((s.splitRootExposed root).symm (x, z))).2 j = z j
  rw [MeasurableEquiv.apply_symm_apply]

def rootRemovedExposedVolume [Fintype s.Exposed] (root : s.Active) :
    Measure (s.RootRemovedExposed root → Torus b.side) :=
  Measure.pi fun _ ↦ (volume : Measure (Torus b.side))

instance [Fintype s.Exposed] (root : s.Active) : IsFiniteMeasure (s.rootRemovedExposedVolume root) := by
  unfold rootRemovedExposedVolume
  infer_instance

/-- The distinguished phase-zero variable carries its independent physical volume. -/
theorem measurePreserving_splitRootExposed [Fintype s.Exposed] (root : s.Active) :
    MeasurePreserving (s.splitRootExposed root) s.exposedVolume
      ((volume : Measure (Torus b.side)).prod (s.rootRemovedExposedVolume root)) := by
  let _ : Unique {j : s.Exposed // j = s.rootExposedVertex root} :=
    ⟨⟨⟨s.rootExposedVertex root, rfl⟩⟩, fun j ↦ Subtype.ext j.property⟩
  let _ : Fintype {j : s.Exposed // j = s.rootExposedVertex root} := Subtype.fintype (· = s.rootExposedVertex root)
  let μ := (volume : Measure (Torus b.side))
  have h := measurePreserving_piEquivPiSubtypeProd (fun _ : s.Exposed ↦ μ) (· = s.rootExposedVertex root)
  have hPi : (Measure.pi (fun _ : {j : s.Exposed // j = s.rootExposedVertex root} ↦ μ)) =
      @Measure.pi {j : s.Exposed // j = s.rootExposedVertex root} (fun _ ↦ Torus b.side) Unique.fintype _
        (fun _ ↦ μ) :=
    congrArg (fun inst ↦ @Measure.pi {j : s.Exposed // j = s.rootExposedVertex root}
      (fun _ ↦ Torus b.side) inst _ (fun _ ↦ μ)) (Subsingleton.elim _ _)
  rw [hPi] at h
  exact ((measurePreserving_funUnique μ {j : s.Exposed // j = s.rootExposedVertex root}).prod
    (MeasurePreserving.id (s.rootRemovedExposedVolume root))).comp h

private theorem armVertex_ne_rootExposed (root : s.Active) (a : s.Active) {n : ℕ}
    (hBound : n ≤ 2 * halfPieces k) (hCenter : n ≠ halfPieces k) :
    wholePeriodPieceSlot s.closure k a.val n ≠ (s.rootExposedVertex root).val := by
  intro h
  have hPhase := congrArg Prod.fst h
  have hName := congrArg Prod.snd h
  exact wholePeriodPieceSlot_phaseZero_outside_of_ne_center s.eligible (s.eligible _ a.property)
    hBound hCenter hPhase (hName.symm ▸ root.property)

private theorem freezeAnchor_ne_rootExposed (root : s.Active) (a : s.Arm) :
    (if a.2 then armStart s a else armEnd s a) ≠ s.rootExposedVertex root := by
  rintro h
  rcases a with ⟨a, side⟩
  have hk : 0 < halfPieces k := by unfold halfPieces; omega
  cases side
  · exact s.armVertex_ne_rootExposed root a (n := 2 * halfPieces k) le_rfl (by omega)
      (by simpa only [Bool.false_eq_true, ite_false, armEnd, armVertex, armOffset, two_mul] using congrArg Subtype.val h)
  · exact s.armVertex_ne_rootExposed root a (n := 0) (by omega) (by omega)
      (by simpa only [ite_true, armStart, armVertex, armOffset, Nat.zero_add] using congrArg Subtype.val h)

private theorem freezeMark_eq_rootExposed (a : s.Arm) :
    (if a.2 then armEnd s a else armStart s a) = s.rootExposedVertex a.1 := by
  apply Subtype.ext
  rcases a with ⟨a, side⟩
  cases side <;> simp [armEnd, armStart, armVertex, armOffset, rootExposedVertex]

/-- Every arm sees its fixed anchor and the exposed position of its own name. -/
theorem freezePins_eq_exposed (a : s.Arm) (z : s.ExposedArray) :
    s.freezePins a z = (fun _ ↦ z (if a.2 then armStart s a else armEnd s a),
      fun _ ↦ z (s.rootExposedVertex a.1)) := by
  rw [← s.freezeMark_eq_rootExposed a]
  rcases a with ⟨a, side⟩
  cases side <;> rfl

private theorem rootExposedVertex_injective : Function.Injective s.rootExposedVertex := by
  intro i j h
  apply Subtype.ext
  exact congrArg (fun v : s.Exposed ↦ v.val.2) h

/-- Varying the root leaves the anchors of both arms fixed. Its endpoint is
visible only to an arm attached to the distinguished name. -/
theorem freezePins_insertRootExposed (root : s.Active) (a : s.Arm) (x : Torus b.side)
    (z : s.RootRemovedExposed root → Torus b.side) :
    s.freezePins a ((s.splitRootExposed root).symm (x, z)) =
      (fun _ ↦ z ⟨_, s.freezeAnchor_ne_rootExposed root a⟩,
        fun _ ↦ if h : a.1 = root then x else z ⟨s.rootExposedVertex a.1,
          fun eq ↦ h (s.rootExposedVertex_injective eq)⟩) := by
  rw [s.freezePins_eq_exposed]
  apply Prod.ext
  · funext _
    exact s.insertRootExposed_other root x z ⟨_, s.freezeAnchor_ne_rootExposed root a⟩
  · funext _
    by_cases h : a.1 = root
    · rw [dite_eq_left h, h, s.insertRootExposed_root]
    · rw [dite_eq_right h]
      exact s.insertRootExposed_other root x z ⟨s.rootExposedVertex a.1,
        fun eq ↦ h (s.rootExposedVertex_injective eq)⟩

private theorem exteriorStart_ne_rootExposed (root : s.Active) (q : s.Exterior) :
    exteriorStart s q ≠ s.rootExposedVertex root := by
  intro h
  have he : q.val = (true, root.val) := congrArg Subtype.val h
  apply q.property
  rw [he, ← wholePeriodPieceSlot_center s.closure k root.val]
  exact wholePeriodPieceSlot_mem_armRange s.closure k root.property (by unfold halfPieces; omega)

private theorem exteriorEnd_ne_rootExposed (root : s.Active) (q : s.Exterior) :
    exteriorEnd s q ≠ s.rootExposedVertex root := by
  intro h
  have he : (originalWholePeriodEdge s.closure q.val).2 = (true, root.val) := congrArg Subtype.val h
  let n := halfPieces k - 1
  have hSucc : n + 1 = halfPieces k := by dsimp only [n]; unfold halfPieces; omega
  have hRoot := congrArg Prod.snd (originalWholePeriodEdge_wholePeriodPieceSlot s.closure k root.val n)
  rw [hSucc, wholePeriodPieceSlot_center] at hRoot
  have hs : q.val = wholePeriodPieceSlot s.closure k root.val n :=
    (wholePeriodHalfStep s.closure (Equiv.refl _) (Equiv.refl _)).injective (he.trans hRoot.symm)
  apply q.property
  rw [hs]
  exact wholePeriodPieceSlot_mem_armRange s.closure k root.property (by dsimp only [n]; unfold halfPieces; omega)

/-- Every actual elementary exterior piece keeps both of its physical pins. -/
theorem exteriorEndpoints_insertRootExposed (root : s.Active) (x y : Torus b.side)
    (z : s.RootRemovedExposed root → Torus b.side) (q : s.Exterior) :
    s.exteriorEndpoints ((s.splitRootExposed root).symm (x, z)) q =
      s.exteriorEndpoints ((s.splitRootExposed root).symm (y, z)) q := by
  apply Prod.ext
  · funext _
    exact (s.insertRootExposed_other root x z ⟨_, s.exteriorStart_ne_rootExposed root q⟩).trans
      (s.insertRootExposed_other root y z ⟨_, s.exteriorStart_ne_rootExposed root q⟩).symm
  · funext _
    exact (s.insertRootExposed_other root x z ⟨_, s.exteriorEnd_ne_rootExposed root q⟩).trans
      (s.insertRootExposed_other root y z ⟨_, s.exteriorEnd_ne_rootExposed root q⟩).symm

theorem liftedFreezeArmKernel_insertRootExposed (root : s.Active) (x y : Torus b.side)
    (z : s.RootRemovedExposed root → Torus b.side) (e : s.ExteriorLiftArray)
    (j : s.Active × Fin 2) (hj : j.1 ≠ root) :
    s.liftedFreezeArmKernel j ((s.splitRootExposed root).symm (x, z), e) =
      s.liftedFreezeArmKernel j ((s.splitRootExposed root).symm (y, z), e) := by
  have hTag : (s.freezeArmIndex j).1 ≠ root := hj
  simp only [liftedFreezeArmKernel, freezeArmKernel, Kernel.comap_apply, projectLiftedExterior,
    s.freezePins_insertRootExposed, dite_eq_right hTag]

/-- Actual exterior lifts and every exposed vertex other than the root. -/
abbrev RootRemovedExterior (root : s.Active) :=
  (s.RootRemovedExposed root → Torus b.side) × s.ExteriorLiftArray

/-- The root position splits off without touching any exterior trajectory. -/
def splitRootLiftedExterior (root : s.Active) : s.LiftedExterior ≃ᵐ s.RootRemovedExterior root × Torus b.side :=
  (((s.splitRootExposed root).trans MeasurableEquiv.prodComm).prodCongr
    (MeasurableEquiv.refl _)).trans moveIndependentMiddle

@[simp] theorem splitRootLiftedExterior_apply (root : s.Active) (z : s.LiftedExterior) :
    s.splitRootLiftedExterior root z =
      (((s.splitRootExposed root z.1).2, z.2), z.1 (s.rootExposedVertex root)) := rfl

@[simp] theorem splitRootLiftedExterior_symm_apply (root : s.Active)
    (z : s.RootRemovedExterior root) (x : Torus b.side) :
    (s.splitRootLiftedExterior root).symm (z, x) =
      ((s.splitRootExposed root).symm (x, z.1), z.2) := rfl

abbrev RootRemovedFreezeRecord (F : Finset s.Active) (root : s.Active) :=
  s.RootRemovedExterior root × (FrozenArm F → s.FreezeArm)

/-- Both the original exterior and the actual frozen arms belong to the remainder. -/
def splitRootFreezeRecord (F : Finset s.Active) (root : s.Active) :
    s.PhysicalFreezeBranchRecord F ≃ᵐ s.RootRemovedFreezeRecord F root × Torus b.side :=
  ((s.splitRootLiftedExterior root).prodCongr (MeasurableEquiv.refl _)).trans moveIndependentMiddle

@[simp] theorem splitRootFreezeRecord_apply (F : Finset s.Active) (root : s.Active)
    (z : s.PhysicalFreezeBranchRecord F) :
    s.splitRootFreezeRecord F root z =
      (((s.splitRootLiftedExterior root z.1).1, z.2), z.1.1 (s.rootExposedVertex root)) := rfl

abbrev RootRemovedSurvivor (F : Finset s.Active) (root : s.Active) :=
  {j : RemainingArm F // j.val.1 ≠ root}

private def rootSurvivorIndex (F : Finset s.Active) (root : s.Active) (hRoot : root ∉ F) :
    Fin 2 ≃ {j : RemainingArm F // ¬j.val.1 ≠ root} where
  toFun d := ⟨⟨(root, d), hRoot⟩, not_not_intro rfl⟩
  invFun j := j.val.val.2
  left_inv _ := rfl
  right_inv j := Subtype.ext (Subtype.ext (Prod.ext (not_not.mp j.property).symm rfl))

/-- Read the two root arms in their physical incoming and outgoing order. -/
def splitRootSurvivors (F : Finset s.Active) (root : s.Active) (hRoot : root ∉ F) :
    (RemainingArm F → s.FreezeArm) ≃ᵐ ((s.RootRemovedSurvivor F root → s.FreezeArm) × (Fin 2 → s.FreezeArm)) :=
  (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : RemainingArm F ↦ s.FreezeArm) (fun j ↦ j.val.1 ≠ root)).trans
    ((MeasurableEquiv.refl _).prodCongr (MeasurableEquiv.piCongrLeft
      (fun _ : Fin 2 ↦ s.FreezeArm) (s.rootSurvivorIndex F root hRoot).symm))

@[simp] theorem splitRootSurvivors_other (F : Finset s.Active) (root : s.Active) (hRoot : root ∉ F)
    (u : RemainingArm F → s.FreezeArm) (j : s.RootRemovedSurvivor F root) :
    (s.splitRootSurvivors F root hRoot u).1 j = u j.val := rfl

@[simp] theorem splitRootSurvivors_root (F : Finset s.Active) (root : s.Active) (hRoot : root ∉ F)
    (u : RemainingArm F → s.FreezeArm) (d : Fin 2) :
    (s.splitRootSurvivors F root hRoot u).2 d = u ⟨(root, d), hRoot⟩ := rfl

abbrev RootRemovedFreezeSample (F : Finset s.Active) (root : s.Active) :=
  s.RootRemovedFreezeRecord F root × (s.RootRemovedSurvivor F root → s.FreezeArm)

/-- Exactly split off the distinguished physical position and both of its
tagged arm samples from a whole-period freezing branch. -/
def splitRootFreezeSample (F : Finset s.Active) (root : s.Active) (hRoot : root ∉ F) :
    s.PhysicalFreezeBranchSample F ≃ᵐ s.RootRemovedFreezeSample F root × (Torus b.side × (Fin 2 → s.FreezeArm)) :=
  let e := s.splitRootFreezeRecord F root
  let f := s.splitRootSurvivors F root hRoot
  { toFun p := (((e p.1).1, (f p.2).1), ((e p.1).2, (f p.2).2))
    invFun p := (e.symm (p.1.1, p.2.1), f.symm (p.1.2, p.2.2))
    left_inv := fun p ↦ Prod.ext (e.symm_apply_apply p.1) (f.symm_apply_apply p.2)
    right_inv := fun p ↦ by
      change (((e (e.symm (p.1.1, p.2.1))).1, (f (f.symm (p.1.2, p.2.2))).1),
        (e (e.symm (p.1.1, p.2.1))).2, (f (f.symm (p.1.2, p.2.2))).2) = p
      simp
    measurable_toFun :=
      ((e.measurable.comp measurable_fst).fst.prodMk (f.measurable.comp measurable_snd).fst).prodMk
        ((e.measurable.comp measurable_fst).snd.prodMk (f.measurable.comp measurable_snd).snd)
    measurable_invFun :=
      (e.symm.measurable.comp (measurable_fst.fst.prodMk measurable_snd.fst)).prodMk
        (f.symm.measurable.comp (measurable_fst.snd.prodMk measurable_snd.snd)) }

@[simp] theorem splitRootFreezeSample_apply (F : Finset s.Active) (root : s.Active) (hRoot : root ∉ F)
    (p : s.PhysicalFreezeBranchSample F) :
    s.splitRootFreezeSample F root hRoot p =
      (((((s.splitRootExposed root p.1.1.1).2, p.1.1.2), p.1.2), fun j ↦ p.2 j.val),
        p.1.1.1 (s.rootExposedVertex root), fun d ↦ p.2 ⟨(root, d), hRoot⟩) := rfl

/-- A tag fixes the frozen and positive-selected arms and specifies a
distinguished name that is free on both sides. -/
structure FreeRootTag where
  frozen : Finset s.Active
  selection : RemainingArm frozen → Bool
  root : s.Active
  root_unfrozen : root ∉ frozen
  root_unselected : ∀ d : Fin 2, selection ⟨(root, d), root_unfrozen⟩ = false

abbrev TaggedRootRemainder := Σ t : s.FreeRootTag, s.RootRemovedFreezeSample t.frozen t.root

/-- Forget the root position and the root's attached arm samples. The
original root name and the frozen and positive-selection tags are retained. -/
def eraseFreeRoot (t : s.FreeRootTag) (p : s.PhysicalFreezeBranchSample t.frozen) : s.TaggedRootRemainder :=
  ⟨t, (s.splitRootFreezeSample t.frozen t.root t.root_unfrozen p).1⟩

theorem measurable_eraseFreeRoot (t : s.FreeRootTag) : Measurable (s.eraseFreeRoot t) :=
  (Measurable.of_le_map (iInf_le _ t)).comp
    ((s.splitRootFreezeSample t.frozen t.root t.root_unfrozen).measurable.fst)

/-- Reinserting any position and any pair of root arms leaves the tagged
remainder unchanged. -/
theorem eraseFreeRoot_insert (t : s.FreeRootTag) (p : s.RootRemovedFreezeSample t.frozen t.root)
    (x : Torus b.side) (u : Fin 2 → s.FreezeArm) :
    s.eraseFreeRoot t ((s.splitRootFreezeSample t.frozen t.root t.root_unfrozen).symm (p, (x, u))) =
      (⟨t, p⟩ : s.TaggedRootRemainder) := by
  unfold eraseFreeRoot
  rw [MeasurableEquiv.apply_symm_apply]

theorem splitRootFreezeSample_symm_other (F : Finset s.Active) (root : s.Active) (hRoot : root ∉ F)
    (p : s.RootRemovedFreezeSample F root) (d : Torus b.side × (Fin 2 → s.FreezeArm))
    (j : s.RootRemovedSurvivor F root) :
    ((s.splitRootFreezeSample F root hRoot).symm (p, d)).2 j.val = p.2 j :=
  congrArg (fun a : s.RootRemovedFreezeSample F root × (Torus b.side × (Fin 2 → s.FreezeArm)) ↦ a.1.2 j)
    ((s.splitRootFreezeSample F root hRoot).apply_symm_apply (p, d))

/-- Any mutual factor supported by the selected arms is already determined
by the remainder. The free root and its two arm samples can be replaced. -/
theorem freezeMutualDeficit_insertFreeRoot (t : s.FreeRootTag) (v : Interaction)
    (e : s.MutualEdge t.frozen) (hSel : ∀ j ∈ e.toFinset, t.selection j = true)
    (p : s.RootRemovedFreezeSample t.frozen t.root)
    (d₁ d₂ : Torus b.side × (Fin 2 → s.FreezeArm)) :
    let E := s.splitRootFreezeSample t.frozen t.root t.root_unfrozen
    s.freezeMutualDeficit t.frozen v e (fun j ↦ (E.symm (p, d₁)).2 j.val) =
      s.freezeMutualDeficit t.frozen v e (fun j ↦ (E.symm (p, d₂)).2 j.val) := by
  intro E
  congr 1
  funext j
  have hj : j.val.val.1 ≠ t.root := by
    intro h
    have hTag : j.val = ⟨(t.root, j.val.val.2), t.root_unfrozen⟩ :=
      Subtype.ext (Prod.ext h rfl)
    have hTrue := hSel j.val j.property
    rw [hTag, t.root_unselected] at hTrue
    contradiction
  let j' : s.RootRemovedSurvivor t.frozen t.root := ⟨j.val, hj⟩
  exact (s.splitRootFreezeSample_symm_other t.frozen t.root t.root_unfrozen p d₁ j').trans
    (s.splitRootFreezeSample_symm_other t.frozen t.root t.root_unfrozen p d₂ j').symm

/-- The physical cutoff graph is determined by the undeleted anchors. -/
theorem freezeCutoffEdges_insertRootExposed (F : Finset s.Active) (root : s.Active) (r : ℝ) (cap : ℕ)
    (x y : Torus b.side) (z : s.RootRemovedExposed root → Torus b.side) :
    s.freezeCutoffEdges F r cap ((s.splitRootExposed root).symm (x, z)) =
      s.freezeCutoffEdges F r cap ((s.splitRootExposed root).symm (y, z)) := by
  let X := (s.splitRootExposed root).symm (x, z)
  let Y := (s.splitRootExposed root).symm (y, z)
  have hPin (a : s.Arm) : (s.freezePins a X).1 0 = (s.freezePins a Y).1 0 := by
    simp only [X, Y, s.freezePins_insertRootExposed]
  have hAnchor (j : RemainingArm F) : s.observedFreezeAnchor F X j = s.observedFreezeAnchor F Y j :=
    hPin (s.freezeArmIndex j.val)
  have hNeighbors (j : RemainingArm F) : s.freezeAnchorNeighbors F r X j = s.freezeAnchorNeighbors F r Y j := by
    unfold freezeAnchorNeighbors
    simp only [hAnchor, hPin]
  change s.freezeCutoffEdges F r cap X = s.freezeCutoffEdges F r cap Y
  ext e
  simp only [s.mem_freezeCutoffEdges, hAnchor, hNeighbors]

section Reference

variable [Fintype s.Exposed] [Fintype s.Exterior]

omit [Fintype s.Exposed] in
private theorem exteriorLiftKernel_insertRootExposed (root : s.Active) (x y : Torus b.side)
    (z : s.RootRemovedExposed root → Torus b.side) :
    s.exteriorLiftKernel ((s.splitRootExposed root).symm (x, z)) =
      s.exteriorLiftKernel ((s.splitRootExposed root).symm (y, z)) := by
  change Measure.pi (fun q ↦ exteriorLiftOne s q _) = Measure.pi (fun q ↦ exteriorLiftOne s q _)
  apply congrArg Measure.pi
  funext q
  rw [exteriorLiftOne_apply, exteriorLiftOne_apply]
  have h := s.exteriorEndpoints_insertRootExposed root x y z q
  unfold exteriorHeat
  rw [h]

private def rootRemovedExteriorKernel (root : s.Active) :
    Kernel (s.RootRemovedExposed root → Torus b.side) s.ExteriorLiftArray :=
  s.exteriorLiftKernel.comap (fun z ↦ (s.splitRootExposed root).symm (0, z))
    ((s.splitRootExposed root).symm.measurable.comp (measurable_const.prodMk measurable_id))

private instance (root : s.Active) : IsFiniteKernel (s.rootRemovedExteriorKernel root) := by
  unfold rootRemovedExteriorKernel
  infer_instance

/-- The exterior reference with the distinguished free mark's volume removed. -/
def rootRemovedExteriorMeasure (root : s.Active) : Measure (s.RootRemovedExterior root) :=
  s.rootRemovedExposedVolume root ⊗ₘ s.rootRemovedExteriorKernel root

instance (root : s.Active) : IsFiniteMeasure (s.rootRemovedExteriorMeasure root) := by
  unfold rootRemovedExteriorMeasure
  infer_instance

/-- The exterior path reference factors into the same retained exterior and
independent volume at the distinguished mark. -/
theorem measurePreserving_splitRootLiftedExterior (root : s.Active) :
    MeasurePreserving (s.splitRootLiftedExterior root) s.liftedExteriorMeasure
      ((s.rootRemovedExteriorMeasure root).prod (volume : Measure (Torus b.side))) := by
  let e := (s.splitRootExposed root).trans MeasurableEquiv.prodComm
  let ν := s.rootRemovedExposedVolume root
  let μ := (volume : Measure (Torus b.side))
  let K := s.rootRemovedExteriorKernel root
  have hE : MeasurePreserving e s.exposedVolume (ν.prod μ) :=
    (Measure.measurePreserving_swap (μ := μ) (ν := ν)).comp (s.measurePreserving_splitRootExposed root)
  have hK : s.exteriorLiftKernel.comap e.symm e.symm.measurable = K.comap Prod.fst measurable_fst := by
    ext p : 1
    simp only [K, rootRemovedExteriorKernel, Kernel.comap_apply]
    exact s.exteriorLiftKernel_insertRootExposed root p.2 0 p.1
  have hMap : MeasurePreserving (e.prodCongr (MeasurableEquiv.refl s.ExteriorLiftArray)) s.liftedExteriorMeasure
      ((ν.prod μ) ⊗ₘ K.comap Prod.fst measurable_fst) := by
    refine ⟨(e.prodCongr (MeasurableEquiv.refl _)).measurable, ?_⟩
    rw [liftedExteriorMeasure, map_compProd_baseEquiv, hE.map_eq, hK]
  exact (moveIndependentMiddle_preserving ν μ K).comp hMap

private def rootRemovedFrozenKernel (F : Finset s.Active) (root : s.Active) :
    Kernel (s.RootRemovedExterior root) (FrozenArm F → s.FreezeArm) :=
  (openArmProductKernel fun j : FrozenArm F ↦ s.liftedFreezeArmKernel j.val).comap
    (fun z ↦ (s.splitRootLiftedExterior root).symm (z, 0))
    ((s.splitRootLiftedExterior root).symm.measurable.comp (measurable_id.prodMk measurable_const))

private instance (F : Finset s.Active) (root : s.Active) : IsMarkovKernel (s.rootRemovedFrozenKernel F root) := by
  unfold rootRemovedFrozenKernel
  infer_instance

/-- The physical exterior and frozen lifts carry the same unweighted
reference in every fibre of the distinguished position. -/
def rootRemovedFreezeRecordMeasure (F : Finset s.Active) (root : s.Active) :
    Measure (s.RootRemovedFreezeRecord F root) :=
  s.rootRemovedExteriorMeasure root ⊗ₘ s.rootRemovedFrozenKernel F root

instance (F : Finset s.Active) (root : s.Active) : IsFiniteMeasure (s.rootRemovedFreezeRecordMeasure F root) := by
  unfold rootRemovedFreezeRecordMeasure
  infer_instance

set_option synthInstance.maxHeartbeats 100000 in
/-- Removing a surviving name splits off its position with its original
volume and keeps the exterior and frozen path reference exactly. -/
theorem measurePreserving_splitRootFreezeRecord (F : Finset s.Active) (root : s.Active) (hRoot : root ∉ F) :
    MeasurePreserving (s.splitRootFreezeRecord F root)
      (s.liftedExteriorMeasure ⊗ₘ openArmProductKernel (fun j : FrozenArm F ↦ s.liftedFreezeArmKernel j.val))
      ((s.rootRemovedFreezeRecordMeasure F root).prod (volume : Measure (Torus b.side))) := by
  let e := s.splitRootLiftedExterior root
  let ν := s.rootRemovedExteriorMeasure root
  let μ := (volume : Measure (Torus b.side))
  let J := openArmProductKernel (fun j : FrozenArm F ↦ s.liftedFreezeArmKernel j.val)
  let K := s.rootRemovedFrozenKernel F root
  let _ : IsFiniteMeasure s.liftedExteriorMeasure := inferInstance
  let _ : IsFiniteMeasure ν := inferInstanceAs (IsFiniteMeasure (s.rootRemovedExteriorMeasure root))
  have hK : J.comap e.symm e.symm.measurable = K.comap Prod.fst measurable_fst := by
    ext p : 1
    simp only [K, rootRemovedFrozenKernel, Kernel.comap_apply, e, splitRootLiftedExterior_symm_apply]
    change Measure.pi (fun j : FrozenArm F ↦ s.liftedFreezeArmKernel j.val _) =
      Measure.pi (fun j : FrozenArm F ↦ s.liftedFreezeArmKernel j.val _)
    apply congrArg Measure.pi
    funext j
    exact s.liftedFreezeArmKernel_insertRootExposed root p.2 0 p.1.1 p.1.2 j.val
      (fun h ↦ hRoot (h ▸ j.property))
  have hMap : MeasurePreserving (e.prodCongr (MeasurableEquiv.refl _)) (s.liftedExteriorMeasure ⊗ₘ J)
      ((ν.prod μ) ⊗ₘ K.comap Prod.fst measurable_fst) := by
    refine ⟨(e.prodCongr (MeasurableEquiv.refl _)).measurable, ?_⟩
    rw [map_compProd_baseEquiv, (s.measurePreserving_splitRootLiftedExterior root).map_eq, hK]
  exact (moveIndependentMiddle_preserving ν μ K).comp hMap

end Reference

end
end BoseEinstein.OpenArmWholePeriodStitch
