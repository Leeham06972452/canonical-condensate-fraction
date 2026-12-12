import BoseEinstein.OpenArmCanonicalSubperiodPositiveRecord

/-! # The retained Gibbs law of the closed subperiod endpoint expansion -/

namespace BoseEinstein

open Filter MeasureTheory ProbabilityTheory Set OpenArmFreezeContext
open scoped ENNReal MeasureTheory

noncomputable section

variable (b : Box) (v : Interaction) (l : ℝ) {r : ℝ} (hr : 0 < r)
  (τ σ : Equiv.Perm (Fin b.particles)) (F : Finset (Fin b.particles))
  (radius regularity clearance : ℝ) (anchorCap visitorCap : ℕ)
  (baseline : OpenArmPhysicalFreezeRecord (Fin b.particles) (Fin b.particles × Fin 2) b.side)
  (fill : CanonicalSubperiodLift b)

private abbrev LiveMark (b : Box) (F : Finset (Fin b.particles)) := {i : Fin b.particles // i ∉ F}

private def remainingArmEquiv (F : Finset (Fin b.particles)) : RemainingArm F ≃ LiveMark b F × Fin 2 where
  toFun j := (⟨j.val.1, j.property⟩, j.val.2)
  invFun j := ⟨(j.1.val, j.2), j.1.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The product of the two closed arm factors at one variable mark. -/
def canonicalSubperiodPairedArmFactor (e : SubperiodFrozenMarkExterior b F) (i : LiveMark b F) :
    Torus b.side → ℝ≥0∞ :=
  fun x ↦ ∏ d : Fin 2, canonicalSubperiodRecordedArmDensity b v hr τ σ Finset.univ F radius
    regularity clearance anchorCap visitorCap baseline fill ⟨(i.val, d), i.property⟩ (e, x)

/-- The fixed closed positions impose precisely the frozen-mark clearance mask. -/
def canonicalSubperiodFixedAllowed (F : Finset (Fin b.particles)) (clearance : ℝ)
    (e : SubperiodFrozenMarkExterior b F) : Set (Torus b.side) :=
  {x | ∀ j : F, clearance < torusDistance b.side x (e.1.2 j)}

/-- Individual Gibbs factors of the surviving closed pairs, with the
frozen-mark exclusions absorbed into each unary. -/
def canonicalSubperiodRetainedUnary (e : SubperiodFrozenMarkExterior b F)
    (i : LiveMark b F) : Torus b.side → ℝ :=
  (canonicalSubperiodFixedAllowed b F clearance e).indicator
    (fun x ↦ (canonicalSubperiodPairedArmFactor b v hr τ σ F radius regularity clearance
      anchorCap visitorCap baseline fill e i x).toReal)

set_option maxHeartbeats 1400000 in
theorem measurable_canonicalSubperiodRetainedUnary (i : LiveMark b F) :
    Measurable (fun p : SubperiodFrozenMarkExterior b F × Torus b.side ↦
      canonicalSubperiodRetainedUnary b v hr τ σ F radius regularity clearance
        anchorCap visitorCap baseline fill p.1 i p.2) := by
  let Z := SubperiodFrozenMarkExterior b F × Torus b.side
  let C : Set Z := {p | p.2 ∈ canonicalSubperiodFixedAllowed b F clearance p.1}
  have hC : MeasurableSet C := by
    have hEq : C = ⋂ j : F, {p : Z | clearance < torusDistance b.side p.2 (p.1.1.2 j)} := by
      ext p
      simp [C, canonicalSubperiodFixedAllowed]
    rw [hEq]
    have hFrozen : Measurable (fun p : Z ↦ p.1.1.2) := measurable_fst.fst.snd
    apply MeasurableSet.iInter
    intro j
    have h := measurableSet_openArmVertexConflict b.side (fun p : Z ↦ p.2)
      (fun p : Z ↦ p.1.1.2 j) measurable_snd ((measurable_pi_apply j).comp hFrozen) univ
      MeasurableSet.univ clearance
    simpa only [mem_univ, true_and, compl_ofPred, not_le] using h.compl
  have hf : Measurable (fun p : Z ↦ canonicalSubperiodPairedArmFactor b v hr τ σ F radius
      regularity clearance anchorCap visitorCap baseline fill p.1 i p.2) :=
    Finset.measurable_prod _ fun d _ ↦ measurable_canonicalSubperiodRecordedArmDensity b v hr τ σ
      Finset.univ F radius regularity clearance anchorCap visitorCap baseline fill ⟨(i.val, d), i.property⟩
  exact hf.ennreal_toReal.indicator hC

private theorem canonicalSubperiodMarkSeparation_univ_iff
    (e : SubperiodFrozenMarkExterior b F) (u : UnfrozenMarkPositions b F) :
    (e, u) ∈ canonicalSubperiodMarkSeparation b Finset.univ F clearance ↔
      (∀ i, u i ∈ canonicalSubperiodFixedAllowed b F clearance e) ∧
        ∀ i j : LiveMark b F, i ≠ j → clearance < torusDistance b.side (u i) (u j) := by
  let z := (splitCanonicalSubperiodFrozenMarks b F).symm (e, u)
  let x := z.1.1.2
  have hF (i : F) : x i.val = e.1.2 i := by
    change (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin b.particles ↦ Torus b.side)
      (fun i ↦ i ∈ F)).symm (e.1.2, u) i.val = _
    simp [MeasurableEquiv.piEquivPiSubtypeProd, Equiv.piEquivPiSubtypeProd_symm_apply, i.property]
  have hU (i : LiveMark b F) : x i.val = u i := by
    change (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin b.particles ↦ Torus b.side)
      (fun i ↦ i ∈ F)).symm (e.1.2, u) i.val = _
    simp [MeasurableEquiv.piEquivPiSubtypeProd, Equiv.piEquivPiSubtypeProd_symm_apply, i.property]
  change (∀ i ∈ Finset.univ \ F, ∀ j ∈ Finset.univ, j ≠ i →
    clearance < torusDistance b.side (x i) (x j)) ↔ _
  constructor
  · intro h
    have aux (i : LiveMark b F) (j : Fin b.particles) (hji : j ≠ i.val) :=
      h i.val (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, i.property⟩) j (Finset.mem_univ _) hji
    refine ⟨fun i j ↦ ?_, fun i j hij ↦ ?_⟩
    · have hji : j.val ≠ i.val := fun he ↦ i.property (he ▸ j.property)
      simpa only [hU, hF] using aux i j.val hji
    · have hji : j.val ≠ i.val := fun he ↦ hij (Subtype.ext he.symm)
      simpa only [hU] using aux i j.val hji
  · rintro ⟨hFixed, hSep⟩ i hi j _ hji
    let a : LiveMark b F := ⟨i, (Finset.mem_sdiff.mp hi).2⟩
    by_cases hj : j ∈ F
    · exact (hU a).symm ▸ (hF ⟨j, hj⟩).symm ▸ hFixed a ⟨j, hj⟩
    · exact (hU a).symm ▸ (hU ⟨j, hj⟩).symm ▸ hSep a ⟨j, hj⟩
        (fun he ↦ hji (congrArg Subtype.val he.symm))

set_option maxHeartbeats 1800000 in
/-- When every initial mark is eligible, the actual closed endpoint
base is the finite Gibbs weight of the two-arm factors at each mark. -/
theorem canonicalSubperiodPhysicalEndpointBase_eq_retainedGibbs
    (e : SubperiodFrozenMarkExterior b F) (u : UnfrozenMarkPositions b F) :
    let c := canonicalSubperiodFrozenRecordWeight b v l (r := r) τ σ F radius regularity clearance
      anchorCap visitorCap baseline fill
    let f := canonicalSubperiodRetainedUnary b v hr τ σ F radius regularity clearance
      anchorCap visitorCap baseline fill
    let E := Finset.univ.filter fun p : LiveMark b F × LiveMark b F ↦ p.1 ≠ p.2
    canonicalSubperiodPhysicalEndpointBase b v l hr τ σ Finset.univ F radius regularity clearance
      anchorCap visitorCap baseline fill (e, u) =
      c e * ENNReal.ofReal (deletionPositionGibbsWeight E (f e)
        (fun x y ↦ if torusDistance b.side x y ≤ clearance then 0 else 1) u) := by
  intro c f E
  let I := LiveMark b F
  let A (j : RemainingArm F) (x : Torus b.side) :=
    canonicalSubperiodRecordedArmDensity b v hr τ σ Finset.univ F radius regularity clearance
      anchorCap visitorCap baseline fill j (e, x)
  let k (i : I) := A ⟨(i.val, 0), i.property⟩
  let a (i : I) := A ⟨(i.val, 1), i.property⟩
  let fixed := canonicalSubperiodFixedAllowed b F clearance e
  let bad (x y : Torus b.side) := torusDistance b.side x y ≤ clearance
  let sep := {p : Torus b.side × Torus b.side | ¬ bad p.1 p.2}
  have hFinite (j : RemainingArm F) (x : Torus b.side) : A j x ≠ ∞ :=
    canonicalSubperiodRecordedArmDensity_ne_top b v hr τ σ Finset.univ F radius regularity clearance
      anchorCap visitorCap baseline fill j (e, x)
  have hUnary : f e = openArmPairedUnary (Equiv.refl I) fixed k a := by
    funext i x
    change fixed.indicator
      (fun x ↦ (∏ d : Fin 2, A ⟨(i.val, d), i.property⟩ x).toReal) x =
      fixed.indicator (fun x ↦ (k i x).toReal * (a i x).toReal) x
    simp only [Fin.prod_univ_two, ENNReal.toReal_mul, k, a]
  have hProd :
      (∏ j, A j (u (canonicalSubperiodRemainingPair b F j))) =
        ∏ i, k i (u i) * a i (u i) := by
    rw [← Equiv.prod_comp (remainingArmEquiv b F).symm, Fintype.prod_prod_type]
    simp only [Fin.prod_univ_two]
    rfl
  have hSep : (e, u) ∈ canonicalSubperiodMarkSeparation b Finset.univ F clearance ↔
      u ∈ openArmClosedAllowed fixed sep := by
    exact (canonicalSubperiodMarkSeparation_univ_iff b F clearance e u).trans
      (and_congr_right fun _ ↦ forall_congr' fun _ ↦ forall_congr' fun _ ↦
        imp_congr_right fun _ ↦ not_le.symm)
  rw [hUnary, ← openArmPairedDensity_eq_positionGibbsWeight (Equiv.refl I) fixed bad k a u
    (fun i ↦ hFinite _ _) (fun i ↦ hFinite _ _)]
  unfold canonicalSubperiodPhysicalEndpointBase openArmPairedDensity
  change c e * (canonicalSubperiodMarkSeparation b Finset.univ F clearance).indicator
      (fun p ↦ ∏ j : RemainingArm F, canonicalSubperiodRecordedArmDensity b v hr τ σ Finset.univ F
        radius regularity clearance anchorCap visitorCap baseline fill j
          (p.1, p.2 (canonicalSubperiodRemainingPair b F j))) (e, u) = _
  by_cases hs : (e, u) ∈ canonicalSubperiodMarkSeparation b Finset.univ F clearance
  · rw [indicator_of_mem hs, indicator_of_mem (hSep.mp hs)]
    exact congrArg (c e * ·) hProd
  · rw [indicator_of_notMem hs, indicator_of_notMem (hSep.not.mp hs)]

set_option maxHeartbeats 1600000 in
/-- The actual closed model's selected summand retains a random frozen
record. After recording the positions outside the retained set, it has
the exact normalized retained Gibbs kernel. -/
theorem canonicalSubperiodRecordedSummand_retainedGibbs {l : ℝ} (hl : 0 < l)
    (q : ℝ) (s : RemainingArm F → Bool) (R : Finset (LiveMark b F))
    (hRecord : Measurable (canonicalSubperiodFrozenRecordWeight b v l (r := r) τ σ F radius regularity clearance
      anchorCap visitorCap baseline fill))
    (hInt : ∀ e i, Integrable (canonicalSubperiodRetainedUnary b v hr τ σ F radius regularity clearance
      anchorCap visitorCap baseline fill e i) volume) :
    let I := LiveMark b F
    let ν := canonicalSubperiodFrozenMarkPrior b l hr τ σ F
    let μ := (volume : Measure (Torus b.side))
    let m := canonicalSubperiodEndpointModel b v hr τ σ Finset.univ F radius regularity clearance
      anchorCap visitorCap baseline fill
    let base := canonicalSubperiodPhysicalEndpointBase b v l hr τ σ Finset.univ F radius regularity
      clearance anchorCap visitorCap baseline fill
    let f := canonicalSubperiodRetainedUnary b v hr τ σ F radius regularity clearance
      anchorCap visitorCap baseline fill
    let bad (x y : Torus b.side) := torusDistance b.side x y ≤ clearance
    let T := splitOpenArmRecordedPositions (Z := SubperiodFrozenMarkExterior b F) (X := Torus b.side) R
    let P := (ν.prod (Measure.pi fun _ : I ↦ μ)).withDensity (fun p ↦
      base p * ENNReal.ofReal ((m p.1).selectionWeight q s p.2))
    let G := fun p : (SubperiodFrozenMarkExterior b F × ({i // i ∉ R} → Torus b.side)) ×
        (R → Torus b.side) ↦ deletionRetainedPositionWeight R bad (f p.1.1) (p.1.2, p.2)
    (∀ e, R ⊆ (m e).freePairs s) →
    P.map T = (P.map (Prod.fst ∘ T)) ⊗ₘ deletionExteriorConditional (Measure.pi fun _ : R ↦ μ) G := by
  intro I ν μ m base f bad T P G hFree
  have hPrior := subperiodMarkExteriorPrior_isFinite b hl
  have : IsFiniteMeasure ν := by dsimp [ν, canonicalSubperiodFrozenMarkPrior]; infer_instance
  have : SigmaFinite ν := IsFiniteMeasure.toSigmaFinite ν
  have hMeas : ∀ i, Measurable (fun p : SubperiodFrozenMarkExterior b F × Torus b.side ↦ f p.1 i p.2) :=
    measurable_canonicalSubperiodRetainedUnary b v hr τ σ F radius regularity clearance
      anchorCap visitorCap baseline fill
  have hNonneg (e : SubperiodFrozenMarkExterior b F) (i : I) (x : Torus b.side) : 0 ≤ f e i x :=
    indicator_nonneg (fun _ _ ↦ ENNReal.toReal_nonneg) _
  have hBad : MeasurableSet {p : Torus b.side × Torus b.side | bad p.1 p.2} :=
    measurableSet_le (continuous_torusDistance b.side).measurable measurable_const
  let c := canonicalSubperiodFrozenRecordWeight b v l (r := r) τ σ F radius regularity clearance
      anchorCap visitorCap baseline fill
  let E := Finset.univ.filter fun p : I × I ↦ p.1 ≠ p.2
  have hWeight : base = fun p ↦ c p.1 * ENNReal.ofReal (deletionPositionGibbsWeight E (f p.1)
      (fun x y ↦ if bad x y then 0 else 1) p.2) :=
    funext fun p ↦ canonicalSubperiodPhysicalEndpointBase_eq_retainedGibbs b v l hr τ σ F radius
      regularity clearance anchorCap visitorCap baseline fill p.1 p.2
  have hSel : Measurable (fun p : SubperiodFrozenMarkExterior b F × UnfrozenMarkPositions b F ↦
      (m p.1).selectionWeight q s p.2) :=
    measurable_canonicalSubperiodSelectionWeight b v hr τ σ Finset.univ F radius regularity clearance
      anchorCap visitorCap baseline fill q s
  unfold P
  rw [hWeight]
  exact OpenArmEndpointModel.recordedExteriorSummand_map_split_retained m ν μ q s R hFree hSel c
    hRecord f hMeas hNonneg hInt bad hBad

end
end BoseEinstein
