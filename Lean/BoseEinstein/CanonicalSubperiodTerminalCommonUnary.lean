import BoseEinstein.CanonicalSubperiodTerminalCommonTagged
import BoseEinstein.OpenArmCanonicalSubperiodArmRelink
import BoseEinstein.DeletionTransportSubperiodRouteEnvironmentLaw

/-! # The same physical unary on both terminal readouts -/

namespace BoseEinstein

open MeasureTheory ProbabilityTheory Set OpenArmFreezeContext
open OAI.HardSphere
open scoped ENNReal Classical

open private canonicalSubperiodRecordedArmDensity_eq_split_tested
  from BoseEinstein.OpenArmCanonicalSubperiodArmRelink

noncomputable section

variable (b : Box) (F : Finset (Fin b.particles))
  (s : RemainingArm F → Bool) (τ σ : Equiv.Perm (Fin b.particles))
  (v : Interaction) {r : ℝ} (hr : 0 < r)
  (radius regularity clearance : ℝ) (anchorCap visitorCap : ℕ)
  (baseline : OpenArmPhysicalFreezeRecord (Fin b.particles) (Fin b.particles × Fin 2) b.side)
  (fill : SubperiodSplitArm b)

local notation "Pos" => Torus b.side
local notation "I" => {i : Fin b.particles // i ∉ F}
local notation "G" => SubperiodFrozenMarkExterior b F × (I → Pos)
local notation "D" => subperiodSplitRecordedMarkSet b F s
local notation "paired" => canonicalSubperiodPairedArmFactor b v hr τ σ F radius regularity clearance
  anchorCap visitorCap baseline fill
local notation "tag[" i "," hi "]" => subperiodCommonLabelTag b F s τ σ i hi
local notation "assign[" i "," hi "]" => subperiodCommonLabelAssignment b F s τ σ i hi
local notation "bath[" i "," p "]" => Prod.fst (splitCanonicalSubperiodRootBath b (Subtype.val i) F (Subtype.property i) p)

set_option maxHeartbeats 2200000 in
private theorem subperiodCommonLabel_pairedFactor_eq
    (i : I) (hi : i.val ∉ D) (p : G) (x : Pos) :
    (paired p.1 i x).toReal = ∏ d : Fin 2,
      (subperiodTerminalPairKernel v hr radius regularity clearance anchorCap visitorCap baseline fill
        tag[i, hi] bath[i, p] assign[i, hi] d x).toReal := by
  let root := splitCanonicalSubperiodRootBath b i.val F i.property
  let S := splitSubperiodSplitFrozenMarks b i.val F i.property
  let z := S.symm (root p).1
  let c := splitCanonicalSubperiodFrozenMarks b F (subperiodDiagonalClosedRecord b i.val x z.1, z.2)
  have hc : root c = ((root p).1, x) := by
    rw [show root c = (S z, x) from splitCanonicalSubperiodRootBath_diagonal b i.val F i.property x z,
      S.apply_symm_apply]
  have hObs : c.1 = p.1 := congrArg (fun y ↦ y.1.1) hc
  have hx : c.2 i = x := congrArg Prod.snd hc
  have hExt : p.1.1.1 = (z.1.1.1, z.1.2) := by
    exact (congrArg (fun y ↦ y.1.1.1) (S.apply_symm_apply (root p).1)).symm
  unfold canonicalSubperiodPairedArmFactor
  rw [ENNReal.toReal_prod]
  apply Finset.prod_congr rfl
  intro d _
  apply congrArg ENNReal.toReal
  let j : RemainingArm F := ⟨(i.val, d), i.property⟩
  have h := canonicalSubperiodRecordedArmDensity_eq_split_tested b v hr F radius regularity clearance
    anchorCap visitorCap baseline fill i.val i.property τ σ x z j
  dsimp only at h
  change canonicalSubperiodRecordedArmDensity b v hr τ σ Finset.univ F radius regularity clearance
      anchorCap visitorCap baseline fill j (c.1, c.2 i) =
    canonicalSubperiodArmHeat b r τ σ c.1.1.1 j.val (c.2 i) *
      subperiodSplitTestedArmMeasure b i.val v τ σ F hr x x radius regularity clearance
        anchorCap visitorCap baseline Finset.univ fill z j univ at h
  rw [hObs, hx] at h
  rw [h]
  change _ = subperiodSplitObservedArmFactor b i.val v hr τ σ F radius regularity clearance
    anchorCap visitorCap baseline fill x x z j
  unfold subperiodSplitObservedArmFactor
  congr 1
  rw [canonicalSubperiodArmHeat, subperiodSplitArmFreeHeat, hExt]
  have hh : subperiodHalfAt (x, x) d = x := by fin_cases d <;> rfl
  rw [show subperiodSplitMarkPosition b i.val x x z.1 j.val.1 j.val.2 =
    subperiodHalfAt (x, x) d from subperiodSplitMarkPosition_root b i.val x x z.1 d, hh]

set_option maxHeartbeats 2600000 in
/-- The exterior-only raw unary in the common law agrees with the deleted
assignment unary when the retained set is the same on both readouts. -/
theorem canonicalSubperiodCommonUnary_eq_terminalRaw
    (cells : I → Set Pos) (R : Finset I) (i : R) (hi : i.val.val ∉ D)
    (hCell : cells i.val = univ) (width : ℝ) (p : G)
    (hRet : ∀ j : {j : Fin b.particles // j ≠ i.val.val},
      j ∈ subperiodTerminalOtherRetained tag[i.val, hi] bath[i.val, p] assign[i.val, hi] width ↔
        ∃ hj : j.val ∉ F, (⟨j.val, hj⟩ : I) ∈ R) :
    canonicalSubperiodCommonUnary b v hr τ σ F radius regularity clearance anchorCap visitorCap baseline fill
      cells R i (splitOpenArmRecordedPositions R p).1 =
      subperiodTerminalRetainedUnaryRaw v hr radius regularity clearance anchorCap visitorCap baseline fill
        tag[i.val, hi] bath[i.val, p] assign[i.val, hi] width := by
  let t := tag[i.val, hi]
  let a := assign[i.val, hi]
  let root := splitCanonicalSubperiodRootBath b i.val.val F i.val.property
  let S := splitSubperiodSplitFrozenMarks b i.val.val F i.val.property
  let y := (root p).1
  let J := subperiodTerminalOtherRetained t y a width
  let center := subperiodTerminalBathCenter t y
  let C := canonicalSubperiodFixedAllowed b F clearance p.1
  let O := deletionRetainedPositionMask R (fun x y ↦ torusDistance b.side x y ≤ clearance)
    (splitOpenArmRecordedPositions R p).1.2
  let A := deletionRetainedFixedAllowed b.side (Finset.univ \ J) center clearance
  have hCenterF (j : F) : center ⟨j.val, fun h ↦ i.val.property
      ((show j.val = i.val.val from h) ▸ j.property)⟩ = p.1.1.2 j :=
    congrArg (fun y ↦ y.1.1.2 j) (S.apply_symm_apply y)
  have hCenterO (j : {j : Fin b.particles // j ≠ i.val.val}) (hj : j.val ∉ F) :
      center j = p.2 ⟨j.val, hj⟩ :=
    congrArg (fun y ↦ y.2 ⟨j.val, hj, j.property⟩) (S.apply_symm_apply y)
  have hAllowed (x : Pos) : x ∈ A ↔
      ∀ j : {j : Fin b.particles // j ≠ t.1}, j ∉ J → clearance < torusDistance b.side x (center j) := by
    simp only [A, deletionRetainedFixedAllowed, mem_compl_iff, mem_iUnion, not_exists,
      Finset.mem_sdiff, Finset.mem_univ, true_and, deletionTorusExclusionBall, mem_ofPred_eq, not_le]
    simp_rw [torusDistance_comm b.side _ x]
  have hOut (x : Pos) : x ∈ O ↔
      ∀ j : {j : I // j ∉ R}, clearance < torusDistance b.side x (p.2 j.val) := by
    change (∀ j : {j : I // j ∉ R}, ¬ torusDistance b.side x (p.2 j.val) ≤ clearance ∧
      ¬ torusDistance b.side (p.2 j.val) x ≤ clearance) ↔ _
    simp [torusDistance_comm b.side x]
  have hMask : O ∩ C = A := by
    ext x
    rw [mem_inter_iff, hAllowed, hOut]
    change (_ ∧ ∀ j : F, clearance < torusDistance b.side x (p.1.1.2 j)) ↔ _
    constructor
    · rintro ⟨hO, hF⟩ j hj
      by_cases hf : j.val ∈ F
      · rw [show center j = p.1.1.2 ⟨j.val, hf⟩ from hCenterF ⟨j.val, hf⟩]
        exact hF ⟨j.val, hf⟩
      · rw [hCenterO j hf]
        exact hO ⟨⟨j.val, hf⟩, fun hm ↦ hj ((hRet j).mpr ⟨hf, hm⟩)⟩
    · intro h
      constructor
      · intro j
        have hne : j.val.val ≠ i.val.val := fun he ↦ j.property ((Subtype.ext he).symm ▸ i.property)
        let k : {j : Fin b.particles // j ≠ i.val.val} := ⟨j.val.val, hne⟩
        have hk : k ∉ J := fun hk ↦ j.property (by obtain ⟨hf, hm⟩ := (hRet k).mp hk; exact hm)
        simpa only [hCenterO k j.val.property] using h k hk
      · intro j
        let k : {j : Fin b.particles // j ≠ i.val.val} :=
          ⟨j.val, fun he ↦ i.val.property (he ▸ j.property)⟩
        have hk : k ∉ J := fun hk ↦ by obtain ⟨hf, _⟩ := (hRet k).mp hk; exact hf j.property
        have hc : center k = p.1.1.2 j := hCenterF j
        simpa only [hc] using h k hk
  change O.indicator ((cells i.val).indicator (C.indicator (fun x ↦ (paired p.1 i.val x).toReal))) =
    A.indicator _
  rw [hCell, indicator_univ, indicator_indicator, hMask]
  congr 1
  funext x
  exact subperiodCommonLabel_pairedFactor_eq b F s τ σ v hr radius regularity clearance
    anchorCap visitorCap baseline fill i.val hi p x



set_option maxHeartbeats 1250000 in
/-- The deleted and undeleted records select the same compact free pairs,
with the deleted label removed from the bath indexing. -/
theorem subperiodCommonLabel_otherRetained_iff
    (i : I) (hi : i.val ∉ D) (p : G) (width : ℝ)
    (j : {j : Fin b.particles // j ≠ i.val}) :
    j ∈ subperiodTerminalOtherRetained tag[i, hi] bath[i, p] assign[i, hi] width ↔
      ∃ hj : j.val ∉ F, (⟨j.val, hj⟩ : I) ∈
        canonicalSubperiodRouteRetained b τ σ F width p.1 (Finset.univ.filter fun k : I ↦ k.val ∉ D) := by
  let S := splitSubperiodSplitFrozenMarks b i.val F i.property
  let z := S.symm bath[i, p]
  have hOuter : z.1.2 = p.1.1.1.2 :=
    congrArg (fun y ↦ y.1.1.1.2) (S.apply_symm_apply bath[i, p])
  let loc (d : Fin 2) := (subperiodHalfAt p.1.1.1.2 d).1
    ((subperiodCanonicalAssignment τ σ d).symm j.val)
  have hRead (d : Fin 2) :
      (subperiodHalfAt (subperiodTerminalSplitRecord tag[i, hi] bath[i, p]).1.2 d).1
        ((subperiodCanonicalAssignment assign[i, hi].1.val assign[i, hi].2.val d).symm j.val) =
      loc d := by
    change (subperiodHalfAt z.1.2 d).1 ((subperiodCanonicalAssignment τ σ d).symm j.val) = loc d
    rw [hOuter]
  let pin (k : Fin b.particles) (d : Fin 2) :=
    (subperiodHalfAt (subperiodTerminalSplitRecord tag[i, hi] bath[i, p]).1.2 d).1
      ((subperiodCanonicalAssignment assign[i, hi].1.val assign[i, hi].2.val d).symm k)
  change j ∈ (Finset.univ : Finset {k : Fin b.particles // k ≠ i.val}).filter
      (fun k ↦ k.val ∉ D ∧ torusDistance b.side (pin k.val 0) (pin k.val 1) ≤ width) ↔ _
  simp only [Finset.mem_univ, true_and, canonicalSubperiodRouteRetained, Finset.mem_filter]
  have hPin (d : Fin 2) : pin j.val d = loc d := hRead d
  rw [hPin 0, hPin 1]
  change j.val ∉ D ∧ torusDistance b.side (loc 0) (loc 1) ≤ width ↔
    ∃ _ : j.val ∉ F, j.val ∉ D ∧ torusDistance b.side (loc 0) (loc 1) ≤ width
  exact ⟨fun h ↦ ⟨fun hj ↦ h.1 (subset_subperiodSplitRecordedMarkSet b F s hj), h⟩, fun ⟨_, h⟩ ↦ h⟩

variable (l : ℝ)

set_option maxHeartbeats 3100000 in
/-- The fixed-cell common-environment label term is the existing physical
unary-weighted assignment deletion on every compatible outer slice. -/
theorem canonicalSubperiodCommonLabel_eq_terminalAssignmentUnaryDeletion
    (q width : ℝ) (cells : I → Set Pos) (hCell : ∀ j, MeasurableSet (cells j))
    (R : Finset I) (i : R) (hi : i.val.val ∉ D) (hRootCell : cells i.val = univ)
    (B : R → Set (SubperiodFrozenMarkExterior b F × ({j : I // j ∉ R} → Pos)))
    (Q : Set Pos) {denom : ℝ} (hDenom : 0 < denom)
    (A : Set (SubperiodRemainderFibre b tag[i.val, hi])) (hA : MeasurableSet A)
    (hEvent : ∀ p : G, bath[i.val, p] ∈ A ↔
      (∀ j, p.2 j ∈ cells j) ∧ (splitOpenArmRecordedPositions R p).1 ∈ B i)
    (hRet : ∀ p : G, bath[i.val, p] ∈ A → ∀ j : {j : Fin b.particles // j ≠ i.val.val},
      j ∈ subperiodTerminalOtherRetained tag[i.val, hi] bath[i.val, p] assign[i.val, hi] width ↔
        ∃ hj : j.val ∉ F, (⟨j.val, hj⟩ : I) ∈ R) :
    let P := canonicalSubperiodCommonCellLaw b v l hr τ σ F radius regularity clearance
      anchorCap visitorCap baseline fill q s cells
    let w := canonicalSubperiodCommonLabelWeight b v hr τ σ F radius regularity clearance
      anchorCap visitorCap baseline fill cells R B denom Q i
    (P.withDensity (fun p ↦ ENNReal.ofReal (w (splitOpenArmRecordedPositions R p).1))).map
        (subperiodCommonLabelErase b F s τ σ i.val hi) =
      (canonicalSubperiodTerminalAssignmentUnaryDeletion v l hr radius regularity clearance anchorCap
        visitorCap baseline fill tag[i.val, hi] assign[i.val, hi] q width Q A (ENNReal.ofReal denom)⁻¹).map
          (Sigma.mk tag[i.val, hi]) := by
  intro P w
  let t := tag[i.val, hi]
  let a := assign[i.val, hi]
  let φ : G → SubperiodRemainderFibre b t := Prod.fst ∘
    splitCanonicalSubperiodRootBath b i.val.val F i.val.property
  let M := canonicalSubperiodClosedSelectionSummand b v l hr τ σ F radius regularity clearance
    anchorCap visitorCap baseline fill q s
  let C : Set G := {p | ∀ j, p.2 j ∈ cells j}
  let f (p : G) := ENNReal.ofReal (w (splitOpenArmRecordedPositions R p).1)
  let U (z : SubperiodRemainderFibre b t) := ∫ x in Q,
    subperiodTerminalRetainedUnaryDensity v hr radius regularity clearance anchorCap visitorCap
      baseline fill t z a width x
  let g (z : SubperiodRemainderFibre b t) := ENNReal.ofReal (U z / denom)
  have hφ : Measurable φ := measurable_fst.comp (splitCanonicalSubperiodRootBath b i.val.val F i.val.property).measurable
  have hC : MeasurableSet C := by
    have hCeq : C = (Prod.snd : G → (I → Pos)) ⁻¹' ((univ : Set I).pi cells) := by
      ext p
      simp [C]
    rw [hCeq]
    exact measurable_snd (MeasurableSet.pi (Set.to_countable _) (fun j _ ↦ hCell j))
  have hU : Measurable U :=
    measurable_subperiodTerminalUnaryCellProbability t a v hr radius regularity clearance
      anchorCap visitorCap baseline fill width Q
  have hg : Measurable g := (hU.div_const denom).ennreal_ofReal
  have heq : C.indicator f = (φ ⁻¹' A).indicator (g ∘ φ) := by
    funext p
    by_cases hp : φ p ∈ A
    · have hp' := (hEvent p).mp hp
      rw [indicator_of_mem (show p ∈ C from hp'.1), indicator_of_mem (show p ∈ φ ⁻¹' A from hp)]
      unfold f w canonicalSubperiodCommonLabelWeight
      rw [indicator_of_mem hp'.2]
      change ENNReal.ofReal ((∫ x in Q, deletionNormalizedDensity volume
        (canonicalSubperiodCommonUnary b v hr τ σ F radius regularity clearance anchorCap visitorCap
          baseline fill cells R i (splitOpenArmRecordedPositions R p).1) x) / denom) =
        ENNReal.ofReal (U (φ p) / denom)
      rw [canonicalSubperiodCommonUnary_eq_terminalRaw b F s τ σ v hr radius regularity clearance
        anchorCap visitorCap baseline fill cells R i hi hRootCell width p (hRet p hp)]
      rfl
    · rw [indicator_of_notMem (show p ∉ φ ⁻¹' A from hp)]
      by_cases hpc : p ∈ C
      · rw [indicator_of_mem hpc]
        have hn : (splitOpenArmRecordedPositions R p).1 ∉ B i := fun hb ↦ hp ((hEvent p).mpr ⟨hpc, hb⟩)
        simp only [f, w, canonicalSubperiodCommonLabelWeight, indicator_of_notMem hn, ENNReal.ofReal_zero]
      · exact indicator_of_notMem hpc _
  have hLaw : (P.withDensity f).map φ = ((M.map φ).restrict A).withDensity g := by
    change (((M.restrict C).withDensity f).map φ) = _
    rw [← withDensity_indicator hC, heq, withDensity_indicator (hφ hA),
      map_withDensity_comp_of_preserving (ν := (M.restrict (φ ⁻¹' A)).map φ) ⟨hφ, rfl⟩ hg,
      ← Measure.restrict_map hφ hA]
  have hErase : subperiodCommonLabelErase b F s τ σ i.val hi = Sigma.mk t ∘ φ := rfl
  have hMk : Measurable (Sigma.mk t : SubperiodRemainderFibre b t → SubperiodRemainder b) :=
    Measurable.of_le_map (iInf_le _ t)
  rw [hErase, ← Measure.map_map hMk hφ, hLaw]
  congr 1
  have hBase : M.map φ = canonicalSubperiodTerminalAssignmentDeletion b v l hr radius regularity clearance
      anchorCap visitorCap baseline fill t a q univ := by
    unfold canonicalSubperiodTerminalAssignmentDeletion
    change M.map φ = (M.restrict {p | p.2 i.val ∈ (univ : Set Pos)}).map φ
    simp
  rw [hBase, canonicalSubperiodTerminalAssignmentUnaryDeletion, ← withDensity_smul _ hU.ennreal_ofReal]
  congr 1
  funext z
  change ENNReal.ofReal (U z / denom) = (ENNReal.ofReal denom)⁻¹ * ENNReal.ofReal (U z)
  rw [ENNReal.ofReal_div_of_pos hDenom, div_eq_mul_inv, mul_comm]

end
end BoseEinstein
