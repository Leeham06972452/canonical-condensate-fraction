import BoseEinstein.OpenArmWholePeriodOpenSelectionLocality

/-! Phase-zero position edits preserve the physical whole-period cutoff graph. -/

namespace BoseEinstein.OpenArmWholePeriodStitch

open MeasureTheory ProbabilityTheory OpenArmFreezeContext MarkedSegment OAI.HardSphere
open scoped Classical

open private freezeAnchor_ne_rootExposed freezeMark_eq_rootExposed rootExposedVertex_injective
  exteriorStart_ne_rootExposed exteriorEnd_ne_rootExposed from BoseEinstein.OpenArmWholePeriodTaggedRemainderCoordinates
open private armStart armEnd exteriorStart exteriorEnd from BoseEinstein.OpenArmWholePeriodStitchFibres
open private exteriorLiftOne exteriorLiftOne_apply exteriorHeat from BoseEinstein.OpenArmWholePeriodExteriorLifts

noncomputable section

variable {b : Box} {k : ℕ} (s : OpenArmWholePeriodStitch b k)

/-- Replace the phase-zero position at each edited mark, keeping all
other exposed coordinates fixed. -/
def warmSeamEditExposed (G : Finset s.Active) (x : G → Torus b.side) (z : s.ExposedArray) :
    s.ExposedArray := fun j ↦
  if h : ∃ i : G, s.rootExposedVertex i.val = j then x (Classical.choose h) else z j

theorem warmSeamEditExposed_at_mark (G : Finset s.Active) (x : G → Torus b.side)
    (z : s.ExposedArray) (i : G) :
    s.warmSeamEditExposed G x z (s.rootExposedVertex i.val) = x i := by
  have h : ∃ j : G, s.rootExposedVertex j.val = s.rootExposedVertex i.val := ⟨i, rfl⟩
  rw [warmSeamEditExposed, dite_eq_left h]
  exact congrArg x (Subtype.ext (rootExposedVertex_injective s (Classical.choose_spec h)))

theorem warmSeamEditExposed_off_marks (G : Finset s.Active) (x : G → Torus b.side)
    (z : s.ExposedArray) (j : s.Exposed) (hj : ∀ i : G, s.rootExposedVertex i.val ≠ j) :
    s.warmSeamEditExposed G x z j = z j := by
  rw [warmSeamEditExposed, dite_eq_right (fun ⟨i, hi⟩ ↦ hj i hi)]

theorem measurable_warmSeamEditExposed (G : Finset s.Active) :
    Measurable (fun p : (G → Torus b.side) × s.ExposedArray ↦ s.warmSeamEditExposed G p.1 p.2) := by
  apply measurable_pi_iff.mpr
  intro j
  by_cases h : ∃ i : G, s.rootExposedVertex i.val = j
  · simp only [warmSeamEditExposed, dite_eq_left h]
    exact (measurable_pi_apply (Classical.choose h)).comp measurable_fst
  · simp only [warmSeamEditExposed, dite_eq_right h]
    exact (measurable_pi_apply j).comp measurable_snd

/-- The outer (phase-one) anchor of every arm, including either arm of
an edited mark, keeps its original position. -/
theorem freezePins_anchor_warmSeamEditExposed (G : Finset s.Active) (x : G → Torus b.side)
    (z : s.ExposedArray) (a : s.Arm) :
    (s.freezePins a (s.warmSeamEditExposed G x z)).1 = (s.freezePins a z).1 := by
  rw [s.freezePins_eq_exposed, s.freezePins_eq_exposed]
  funext i
  exact s.warmSeamEditExposed_off_marks G x z _ (fun j h ↦ freezeAnchor_ne_rootExposed s j.val a h.symm)

/-- An arm attached to an unedited mark keeps both physical pins. -/
theorem freezePins_warmSeamEditExposed_of_notMem (G : Finset s.Active) (x : G → Torus b.side)
    (z : s.ExposedArray) (a : s.Arm) (ha : a.1 ∉ G) :
    s.freezePins a (s.warmSeamEditExposed G x z) = s.freezePins a z := by
  refine Prod.ext (s.freezePins_anchor_warmSeamEditExposed G x z a) ?_
  rw [s.freezePins_eq_exposed, s.freezePins_eq_exposed]
  funext i
  exact s.warmSeamEditExposed_off_marks G x z _ (fun j h ↦ ha (rootExposedVertex_injective s h ▸ j.property))

/-- The exposure edit leaves the complete anchor neighborhood of each
surviving arm unchanged, including the original anchor count. -/
theorem freezeAnchorNeighbors_warmSeamEditExposed (F G : Finset s.Active) (r : ℝ)
    (x : G → Torus b.side) (z : s.ExposedArray) (j : RemainingArm F) :
    s.freezeAnchorNeighbors F r (s.warmSeamEditExposed G x z) j = s.freezeAnchorNeighbors F r z j := by
  unfold freezeAnchorNeighbors observedFreezeAnchor
  simp only [s.freezePins_anchor_warmSeamEditExposed]

theorem freezeCutoffEdges_warmSeamEditExposed (F G : Finset s.Active) (r : ℝ) (cap : ℕ)
    (x : G → Torus b.side) (z : s.ExposedArray) :
    s.freezeCutoffEdges F r cap (s.warmSeamEditExposed G x z) = s.freezeCutoffEdges F r cap z := by
  ext e
  simp only [s.mem_freezeCutoffEdges, s.freezeAnchorNeighbors_warmSeamEditExposed,
    observedFreezeAnchor, s.freezePins_anchor_warmSeamEditExposed]

/-- Each physical piece outside the opened arm windows retains its
original endpoint pair. -/
theorem exteriorEndpoints_warmSeamEditExposed (G : Finset s.Active) (x : G → Torus b.side)
    (z : s.ExposedArray) (q : s.Exterior) :
    s.exteriorEndpoints (s.warmSeamEditExposed G x z) q = s.exteriorEndpoints z q := by
  apply Prod.ext
  · funext i
    exact s.warmSeamEditExposed_off_marks G x z _ (fun j h ↦ exteriorStart_ne_rootExposed s j.val q h.symm)
  · funext i
    exact s.warmSeamEditExposed_off_marks G x z _ (fun j h ↦ exteriorEnd_ne_rootExposed s j.val q h.symm)

theorem exteriorLiftKernel_warmSeamEditExposed [Fintype s.Exterior]
    (G : Finset s.Active) (x : G → Torus b.side) (z : s.ExposedArray) :
    s.exteriorLiftKernel (s.warmSeamEditExposed G x z) = s.exteriorLiftKernel z := by
  change Measure.pi (fun q ↦ exteriorLiftOne s q _) = Measure.pi (fun q ↦ exteriorLiftOne s q _)
  apply congrArg Measure.pi
  funext q
  rw [exteriorLiftOne_apply, exteriorLiftOne_apply]
  unfold exteriorHeat
  rw [s.exteriorEndpoints_warmSeamEditExposed]

theorem liftedFreezeArmKernel_warmSeamEditExposed_of_notMem
    (G : Finset s.Active) (x : G → Torus b.side) (z : s.LiftedExterior)
    (j : s.Active × Fin 2) (hj : j.1 ∉ G) :
    s.liftedFreezeArmKernel j (s.warmSeamEditExposed G x z.1, z.2) = s.liftedFreezeArmKernel j z := by
  have h : (s.freezeArmIndex j).1 ∉ G := hj
  simp only [liftedFreezeArmKernel, freezeArmKernel, Kernel.comap_apply, projectLiftedExterior,
    s.freezePins_warmSeamEditExposed_of_notMem G x z.1 _ h]

end
end BoseEinstein.OpenArmWholePeriodStitch
