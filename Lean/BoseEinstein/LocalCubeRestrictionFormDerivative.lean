import BoseEinstein.LocalCubeRestrictionForm

/-!
# Weak derivatives of the local cube restriction

The local form uses only the Cartesian directions of particles in the cube.
The restricted global graph belongs to the closure of the graph of smooth
local derivatives, with the exterior variables treated as parameters.
-/

namespace BoseEinstein

open Function MeasureTheory Set

noncomputable section

local notation "smoothOrder" => ((⊤ : ℕ∞) : WithTop ℕ∞)

variable (b : Box) (S : Finset (Fin b.particles))

/-- A local Cartesian derivative has a label in the cube and a spatial direction. -/
abbrev LocalCubeDirection := S × Fin 3

/-- The wave and its weak derivatives in the cube coordinates. -/
abbrev LocalCubeCutJet (Q : Set (Fin 3 → ℝ)) :=
  LocalCubeCutL2 b S Q × (LocalCubeDirection b S → LocalCubeCutL2 b S Q)

private def localCubeDirectionVector (p : LocalCubeDirection b S) : LocalCubeInside b S :=
  Pi.single p.1 (Pi.single p.2 1)

/-- The derivative in one cube coordinate, with the exterior fixed. -/
def localCubeCutDerivative (F : LocalCubeInside b S × LocalCubeOutside b S → ℂ)
    (p : LocalCubeDirection b S) (z : LocalCubeInside b S × LocalCubeOutside b S) : ℂ :=
  fderiv ℝ (fun x ↦ F (x, z.2)) z.1 (localCubeDirectionVector b S p)

private def localCubeCutLinear : LocalCubeInside b S →L[ℝ] LiftedConfiguration b :=
  ContinuousLinearMap.pi fun i ↦ if h : i ∈ S then ContinuousLinearMap.proj ⟨i, h⟩ else 0

private def localCubeCutExteriorLift (y : LocalCubeOutside b S) : LiftedConfiguration b :=
  fun i ↦ if h : i ∈ S then 0 else localTorusPositionLift b.side (y ⟨i, h⟩)

private def localCubeCutAffine (y : LocalCubeOutside b S) (x : LocalCubeInside b S) :
    LiftedConfiguration b :=
  localCubeCutLinear b S x + localCubeCutExteriorLift b S y

private theorem localCubeCutAffine_apply (y : LocalCubeOutside b S) (x : LocalCubeInside b S)
    (i : Fin b.particles) : localCubeCutAffine b S y x i =
      if h : i ∈ S then x ⟨i, h⟩ else localTorusPositionLift b.side (y ⟨i, h⟩) := by
  by_cases hi : i ∈ S <;>
    simp [localCubeCutAffine, localCubeCutLinear, localCubeCutExteriorLift, hi]

private theorem projectConfiguration_localCubeCutAffine (x : LocalCubeInside b S) (y : LocalCubeOutside b S) :
    projectConfiguration b (localCubeCutAffine b S y x) = localCubeCutJoin b S (x, y) := by
  funext i
  change localTorusPositionProject b.side (localCubeCutAffine b S y x i) = localCubeCutJoin b S (x, y) i
  rw [localCubeCutAffine_apply, localCubeCutJoin_apply]
  split <;> simp_all

private theorem liftConfiguration_localCubeCutJoin (x : LocalCubeInside b S) (y : LocalCubeOutside b S)
    (hx : ∀ i, x i ∈ localHalfOpenCube 0 b.side.val) :
    liftConfiguration b (localCubeCutJoin b S (x, y)) = localCubeCutAffine b S y x := by
  funext i
  change localTorusPositionLift b.side (localCubeCutJoin b S (x, y) i) = localCubeCutAffine b S y x i
  rw [localCubeCutAffine_apply, localCubeCutJoin_apply]
  split
  · exact localTorusPositionLift_project_of_mem b.side _ (hx _)
  · rfl

private theorem localCubeCutLinear_direction (p : LocalCubeDirection b S) :
    localCubeCutLinear b S (localCubeDirectionVector b S p) = Pi.single p.1.val (Pi.single p.2 1) := by
  funext i
  by_cases hi : i ∈ S
  · by_cases he : i = p.1.val
    · simp [localCubeCutLinear, localCubeDirectionVector, ContinuousLinearMap.pi_apply, he]
    · have hp : (⟨i, hi⟩ : S) ≠ p.1 := fun h ↦ he (congrArg Subtype.val h)
      simp [localCubeCutLinear, localCubeDirectionVector, ContinuousLinearMap.pi_apply, hi, hp, he]
  · have he : i ≠ p.1.val := fun h ↦ hi (h ▸ p.1.property)
    simp [localCubeCutLinear, ContinuousLinearMap.pi_apply, hi, he]

private theorem contDiff_localCubeCutAffine (y : LocalCubeOutside b S) :
    ContDiff ℝ smoothOrder (localCubeCutAffine b S y) :=
  (localCubeCutLinear b S).contDiff.add contDiff_const

private theorem fderiv_localCubeCutAffine (x : LocalCubeInside b S) (y : LocalCubeOutside b S) :
    fderiv ℝ (localCubeCutAffine b S y) x = localCubeCutLinear b S := by
  exact ((localCubeCutLinear b S).hasFDerivAt.add_const (localCubeCutExteriorLift b S y)).fderiv

private theorem localCubeCutDerivative_smoothTest {v : Interaction} (f : SmoothTest b v)
    (p : LocalCubeDirection b S) (x : LocalCubeInside b S) (y : LocalCubeOutside b S)
    (hx : ∀ i, x i ∈ localHalfOpenCube 0 b.side.val) :
    localCubeCutDerivative b S (f.toFun ∘ localCubeCutJoin b S) p (x, y) =
      coordinateDerivative b f.toFun (p.1.val, p.2) (localCubeCutJoin b S (x, y)) := by
  let F (X : LiftedConfiguration b) := f.toFun (projectConfiguration b X)
  have hF : (fun x ↦ (f.toFun ∘ localCubeCutJoin b S) (x, y)) = F ∘ localCubeCutAffine b S y := by
    funext x
    simp only [F, Function.comp_apply, projectConfiguration_localCubeCutAffine]
  rw [localCubeCutDerivative, hF, fderiv_comp _ (f.smooth.differentiable (by simp)).differentiableAt
    ((contDiff_localCubeCutAffine b S y).differentiable (by simp)).differentiableAt,
    fderiv_localCubeCutAffine, ContinuousLinearMap.comp_apply, localCubeCutLinear_direction,
    coordinateDerivative, liftConfiguration_localCubeCutJoin b S x y hx]

variable {Q : Set (Fin 3 → ℝ)}

/-- Smooth test graphs need differentiability in the local variables only. -/
def localCubeSmoothJets (Q : Set (Fin 3 → ℝ)) : Set (LocalCubeCutJet b S Q) :=
  {u | ∃ F : LocalCubeInside b S × LocalCubeOutside b S → ℂ,
    (∀ y, ContDiff ℝ smoothOrder (fun x ↦ F (x, y))) ∧
      (u.1 =ᵐ[localCubeCutMeasure b S Q] F) ∧
      ∀ p, u.2 p =ᵐ[localCubeCutMeasure b S Q] localCubeCutDerivative b S F p}

variable (hQ : MeasurableSet Q) (hSub : Q ⊆ localHalfOpenCube 0 b.side.val)

/-- The jet restriction discards derivatives in the exterior directions. -/
def localCubeCutRestrictJet : Jet b →L[ℂ] LocalCubeCutJet b S Q :=
  let R := localCubeCutRestrict b S hQ hSub
  (R.comp (ContinuousLinearMap.fst ℂ _ _)).prod
    (ContinuousLinearMap.pi fun p : LocalCubeDirection b S ↦
      R.comp ((ContinuousLinearMap.proj (p.1.val, p.2)).comp (ContinuousLinearMap.snd ℂ _ _)))

@[simp] theorem localCubeCutRestrictJet_fst (u : Jet b) :
    (localCubeCutRestrictJet b S hQ hSub u).1 = localCubeCutRestrict b S hQ hSub u.1 := rfl

@[simp] theorem localCubeCutRestrictJet_snd (u : Jet b) (p : LocalCubeDirection b S) :
    (localCubeCutRestrictJet b S hQ hSub u).2 p = localCubeCutRestrict b S hQ hSub (u.2 (p.1.val, p.2)) := rfl

/-- Each local derivative retains its exact squared norm on the corresponding branch. -/
theorem norm_localCubeCutRestrictJet_derivative_sq (u : Jet b) (p : LocalCubeDirection b S) :
    ‖(localCubeCutRestrictJet b S hQ hSub u).2 p‖ ^ 2 =
      ∫ X in localCubeTorusCut b S Q, ‖u.2 (p.1.val, p.2) X‖ ^ 2 :=
  norm_localCubeCutRestrict_sq b S hQ hSub (u.2 (p.1.val, p.2))

/-- The full branch sum is exactly the global kinetic integral with each
direction counted only when its particle lies in the cube. -/
theorem sum_norm_localCubeCutRestrictJet_derivative_sq (u : Jet b) :
    (∑ S : Finset (Fin b.particles), ∑ p : LocalCubeDirection b S,
      ‖(localCubeCutRestrictJet b S hQ hSub u).2 p‖ ^ 2) =
      ∑ p : Direction b, ∫ X in {X | localTorusPositionLift b.side (X p.1) ∈ Q}, ‖u.2 p X‖ ^ 2 := by
  classical
  let E (S : Finset (Fin b.particles)) (p : Direction b) :=
    ‖localCubeCutRestrict b S hQ hSub (u.2 p)‖ ^ 2
  have hS (S : Finset (Fin b.particles)) : (∑ p : LocalCubeDirection b S, E S (p.1.val, p.2)) =
      ∑ p : Direction b, if p.1 ∈ S then E S p else 0 := by
    simp only [Fintype.sum_prod_type]
    change (∑ i ∈ S.attach, ∑ j : Fin 3, E S (i.val, j)) = _
    rw [Finset.sum_attach S (fun i : Fin b.particles ↦ ∑ j : Fin 3, E S (i, j))]
    have hFilter : Finset.univ.filter (fun i : Fin b.particles ↦ i ∈ S) = S := by
      ext i
      simp
    have he := congrArg (fun T : Finset (Fin b.particles) ↦ ∑ i ∈ T, ∑ j : Fin 3, E S (i, j)) hFilter
    rw [← he, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : i ∈ S <;> simp [hi]
  simp only [localCubeCutRestrictJet_snd]
  change (∑ S : Finset (Fin b.particles), ∑ p : LocalCubeDirection b S, E S (p.1.val, p.2)) = _
  simp_rw [hS]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun p _ ↦ sum_norm_localCubeCutRestrict_sq_of_label b hQ hSub (u.2 p) p.1

private theorem ae_localCubeCutRestrict_toLp {f : Configuration b → ℂ}
    (hf : MemLp f 2 (volume : Measure (Configuration b))) :
    localCubeCutRestrict b S hQ hSub (hf.toLp f) =ᵐ[localCubeCutMeasure b S Q]
      f ∘ localCubeCutJoin b S :=
  (ae_localCubeCutRestrict b S hQ hSub (hf.toLp f)).trans
    ((measurePreserving_localCubeCutJoin b S hQ hSub).quasiMeasurePreserving.tendsto_ae.eventually
      (ae_restrict_of_ae hf.coeFn_toLp))

theorem localCubeCutRestrictJet_mem_smoothJets {v : Interaction} (f : SmoothTest b v) :
    localCubeCutRestrictJet b S hQ hSub f.jet ∈ localCubeSmoothJets b S Q := by
  refine ⟨f.toFun ∘ localCubeCutJoin b S, fun y ↦ ?_, ae_localCubeCutRestrict_toLp b S hQ hSub f.memLp, ?_⟩
  · simp_rw [Function.comp_apply, ← projectConfiguration_localCubeCutAffine]
    exact f.smooth.comp (contDiff_localCubeCutAffine b S y)
  · intro p
    change localCubeCutRestrict b S hQ hSub ((f.partial_memLp _).toLp _) =ᵐ[localCubeCutMeasure b S Q] _
    apply (ae_localCubeCutRestrict_toLp b S hQ hSub (f.partial_memLp _)).trans
    have hI : MeasurableSet (localCubeInsideSet b S Q) := MeasurableSet.univ_pi fun _ ↦ hQ
    have hO : MeasurableSet (localCubeOutsideSet b S Q) :=
      MeasurableSet.univ_pi fun _ ↦ (hQ.preimage
        (measurePreserving_localTorusPositionLift b.side).measurable).compl
    have hAe : ∀ᵐ z ∂localCubeCutMeasure b S Q, z ∈ localCubeInsideSet b S Q ×ˢ localCubeOutsideSet b S Q := by
      rw [localCubeCutMeasure, Measure.prod_restrict]
      exact ae_restrict_mem (hI.prod hO)
    filter_upwards [hAe] with z hz
    exact (localCubeCutDerivative_smoothTest b S f p z.1 z.2
      (fun i ↦ hSub (mem_univ_pi.1 hz.1 i))).symm

/-- The weak local gradient of a form-domain wave is the restriction of
its global gradient in each retained Cartesian direction. -/
theorem localCubeCutRestrictJet_mem_closure_smoothJets {v : Interaction} {u : Jet b}
    (hu : u ∈ closure (range (SmoothTest.jet (b := b) (v := v)))) :
    localCubeCutRestrictJet b S hQ hSub u ∈ closure (localCubeSmoothJets b S Q) := by
  apply closure_minimal (s := range (SmoothTest.jet (b := b) (v := v))) ?_ ?_ hu
  · rintro _ ⟨f, rfl⟩
    exact subset_closure (localCubeCutRestrictJet_mem_smoothJets b S hQ hSub f)
  · exact isClosed_closure.preimage (localCubeCutRestrictJet b S hQ hSub).continuous

theorem localCubeCutRestrictJet_of_mem_formDomain {v : Interaction} {u : Jet b}
    (hu : u ∈ formDomain b v) :
    localCubeCutRestrictJet b S hQ hSub u ∈ closure (localCubeSmoothJets b S Q) :=
  localCubeCutRestrictJet_mem_closure_smoothJets b S hQ hSub hu.1

end

end BoseEinstein
