import BoseEinstein.OpenArmCanonicalSubperiodRetainedGibbs
import BoseEinstein.SparseFieldSmoothingGaussian

/-! # Measurability and integrability of the closed terminal endpoint weights -/

namespace BoseEinstein

open MeasureTheory ProbabilityTheory Set OpenArmFreezeContext
open OAI.HardSphere OAI.HardSphere.Wiener
open scoped ENNReal

noncomputable section

private theorem measurable_canonicalSubperiodFrozenHeat (b : Box) (l r : ℝ)
    (τ σ : Equiv.Perm (Fin b.particles)) (F : Finset (Fin b.particles)) :
    Measurable (canonicalSubperiodFrozenHeat b l r τ σ F) := by
  let M := SubperiodMarkedExterior b F
  let h (d : Fin 2) (e : M) := (e.1.1, (subperiodHalfAt e.1.2 d).1)
  have hm (d : Fin 2) : Measurable (h d) :=
    measurable_fst.fst.prodMk ((measurable_subperiodHalfAt d).fst.comp measurable_fst.snd)
  let hJ (j : FrozenArm F) (e : M) :=
    ((subperiodHalfAt e.1.2 j.val.2).1
      ((subperiodCanonicalAssignment τ σ j.val.2).symm j.val.1), e.2 ⟨j.val.1, j.property⟩)
  have hJm (j : FrozenArm F) : Measurable (hJ j) :=
    ((measurable_pi_apply _).comp ((hm j.val.2).snd)).prodMk
      ((measurable_pi_apply _).comp measurable_snd)
  have hK (d : Fin 2) : Measurable (bridgeEndpointKernel b l (fun _ ↦ 1) ∘ h d) :=
    (measurable_bridgeEndpointKernel b l measurable_const).comp (hm d)
  have hA (j : FrozenArm F) : Measurable (Function.uncurry (freeTorusHeatKernel b.side r) ∘ hJ j) :=
    (measurable_freeTorusHeatKernel b.side r).comp (hJm j)
  have hP : Measurable (fun e : M ↦
      ∏ j : FrozenArm F, (Function.uncurry (freeTorusHeatKernel b.side r) ∘ hJ j) e) :=
    Finset.measurable_prod _ fun j _ ↦ hA j
  change Measurable (fun e : M ↦ (bridgeEndpointKernel b l (fun _ ↦ 1) (h 0 e) *
    bridgeEndpointKernel b l (fun _ ↦ 1) (h 1 e)) *
      ∏ j : FrozenArm F, (Function.uncurry (freeTorusHeatKernel b.side r) ∘ hJ j) e)
  exact ((hK 0).mul (hK 1)).mul hP

variable (b : Box) (v : Interaction) (l : ℝ) {r : ℝ} (hr : 0 < r)
  (τ σ : Equiv.Perm (Fin b.particles)) (S F : Finset (Fin b.particles))
  (radius regularity clearance : ℝ) (anchorCap visitorCap : ℕ)
  (baseline : OpenArmPhysicalFreezeRecord (Fin b.particles) (Fin b.particles × Fin 2) b.side)
  (fill : CanonicalSubperiodLift b)

set_option maxHeartbeats 1800000 in
theorem measurable_canonicalSubperiodFrozenRecordWeight :
    Measurable (canonicalSubperiodFrozenRecordWeight b v l (r := r) τ σ F radius regularity clearance
      anchorCap visitorCap baseline fill) := by
  let E := SubperiodFrozenMarkExterior b F
  let D := canonicalSubperiodFreezeData b r radius regularity clearance anchorCap visitorCap
  let G := D.dynamicGeometry baseline
  let z (e : E) := canonicalSubperiodArmRecord b F (e, 0)
  have hz : Measurable z := (measurable_canonicalSubperiodArmRecord b F).comp
    (measurable_id.prodMk measurable_const)
  have hV : MeasurableSet {e : E | z e ∈ G.validRecords F F D.markPosition fill} :=
    hz (G.measurableSet_recordedSectionValid F F D.markPosition D.measurable_markPositions fill)
  let h (e : E) := canonicalSubperiodFrozenHeat b l r τ σ F e.1
  have hh : Measurable h := (measurable_canonicalSubperiodFrozenHeat b l r τ σ F).comp measurable_fst
  let ext (d : Fin 2) (e : E) := (subperiodHalfAt e.1.1.2 d).2
  have hExt (d : Fin 2) : Measurable (ext d) :=
    (measurable_subperiodHalfAt d).snd.comp measurable_fst.fst.snd
  let w (d : Fin 2) := interactionPathWeight b v l ∘ ext d
  have hw (d : Fin 2) : Measurable (w d) := (measurable_interactionPathWeight b v l).comp (hExt d)
  let p (e : E) : (FrozenArm F → CanonicalSubperiodLift b) ×
      (RemainingArm F → CanonicalSubperiodLift b) := (e.2, fun _ ↦ fill)
  have hp : Measurable p := measurable_snd.prodMk measurable_const
  let f (d : Fin 2) := (fun q : (FrozenArm F → CanonicalSubperiodLift b) ×
      (RemainingArm F → CanonicalSubperiodLift b) ↦
      canonicalSubperiodLiftedFactor b v r τ σ F d (.inl ()) q.1 q.2) ∘ p
  have hf (d : Fin 2) : Measurable (f d) :=
    (measurable_canonicalSubperiodLiftedFactor b v r τ σ F d (.inl ())).comp hp
  change Measurable ({e : E | z e ∈ G.validRecords F F D.markPosition fill}.indicator
    (h * (w 0 * w 1) * (f 0 * f 1)))
  exact ((hh.mul ((hw 0).mul (hw 1))).mul ((hf 0).mul (hf 1))).indicator hV

private theorem measurableSet_markSeparation (b : Box) (S F : Finset (Fin b.particles)) (c : ℝ) :
    MeasurableSet (canonicalSubperiodMarkSeparation b S F c) := by
  let Q := SubperiodFrozenMarkExterior b F × UnfrozenMarkPositions b F
  let x (p : Q) := (splitConfinedGroups (fun _ : Fin b.particles ↦ Torus b.side) F).symm
    (p.2, p.1.1.2)
  have hx : Measurable x := (splitConfinedGroups (fun _ : Fin b.particles ↦ Torus b.side) F).symm.measurable.comp
    (measurable_snd.prodMk measurable_fst.fst.snd)
  let C (i j : Fin b.particles) := {p : Q | c < torusDistance b.side (x p i) (x p j)}
  have hC (i j : Fin b.particles) : MeasurableSet (C i j) := by
    have h := measurableSet_openArmVertexConflict b.side (fun p : Q ↦ x p i) (fun p : Q ↦ x p j)
      ((measurable_pi_apply i).comp hx) ((measurable_pi_apply j).comp hx) univ MeasurableSet.univ c
    simpa only [C, mem_univ, true_and, compl_ofPred, not_le] using h.compl
  have hEq : canonicalSubperiodMarkSeparation b S F c =
      ⋂ i : {i // i ∈ S \ F}, ⋂ j : S, if j.val = i.val then univ else C i.val j.val := by
    ext p
    change (∀ i ∈ S \ F, ∀ j ∈ S, j ≠ i → c < torusDistance b.side (x p i) (x p j)) ↔ _
    simp only [mem_iInter, Subtype.forall]
    apply forall_congr' fun i ↦ forall_congr' fun _ ↦ forall_congr' fun j ↦ forall_congr' fun _ ↦ ?_
    by_cases hj : j = i
    · simp [hj]
    · rw [ite_eq_right hj]
      exact ⟨fun h ↦ h hj, fun h _ ↦ h⟩
  rw [hEq]
  refine MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦ ?_
  split_ifs
  · exact MeasurableSet.univ
  · exact hC _ _

set_option maxHeartbeats 1800000 in
theorem measurable_canonicalSubperiodPhysicalEndpointBase :
    Measurable (canonicalSubperiodPhysicalEndpointBase b v l hr τ σ S F radius regularity clearance
      anchorCap visitorCap baseline fill) := by
  let Q := SubperiodFrozenMarkExterior b F × UnfrozenMarkPositions b F
  let fact (j : RemainingArm F) := canonicalSubperiodRecordedArmDensity b v hr τ σ S F radius
    regularity clearance anchorCap visitorCap baseline fill j
  let p (j : RemainingArm F) (z : Q) :=
    (z.1, z.2 (canonicalSubperiodRemainingPair b F j))
  have hp (j : RemainingArm F) : Measurable (p j) :=
    measurable_fst.prodMk ((measurable_pi_apply _).comp measurable_snd)
  have hFact (j : RemainingArm F) : Measurable (fact j ∘ p j) :=
    (measurable_canonicalSubperiodRecordedArmDensity b v hr τ σ S F radius regularity clearance
      anchorCap visitorCap baseline fill j).comp (hp j)
  have hProduct : Measurable (fun z : Q ↦ ∏ j : RemainingArm F, (fact j ∘ p j) z) :=
    Finset.measurable_prod _ fun j _ ↦ hFact j
  let c (z : Q) := canonicalSubperiodFrozenRecordWeight b v l (r := r) τ σ F
    radius regularity clearance anchorCap visitorCap baseline fill z.1
  have hRecord : Measurable c := (measurable_canonicalSubperiodFrozenRecordWeight b v l (r := r) τ σ F
    radius regularity clearance anchorCap visitorCap baseline fill).comp measurable_fst
  exact hRecord.mul (hProduct.indicator (measurableSet_markSeparation b S F clearance))

set_option maxHeartbeats 1000000 in
theorem canonicalSubperiodRecordedArmDensity_le_heat (j : RemainingArm F)
    (p : SubperiodFrozenMarkExterior b F × Torus b.side) :
    canonicalSubperiodRecordedArmDensity b v hr τ σ S F radius regularity clearance
      anchorCap visitorCap baseline fill j p ≤
    canonicalSubperiodArmHeat b r τ σ p.1.1.1 j.val p.2 := by
  let H := canonicalSubperiodArmHeat b r τ σ p.1.1.1 j.val p.2
  let K := canonicalSubperiodRecordedArmKernel b hr τ σ F j p
  let w (a : CanonicalSubperiodLift b) := canonicalSubperiodRecordedArmWeight b v (r := r)
    τ σ S F radius regularity clearance anchorCap visitorCap baseline fill j (p, a)
  have hEq := congrArg (fun μ : Measure (CanonicalSubperiodLift b) ↦ μ univ)
    (canonicalSubperiodRecordedArmDensity_smul b v hr τ σ S F radius regularity clearance
      anchorCap visitorCap baseline fill j p)
  simp only [Measure.smul_apply, smul_eq_mul, measure_univ, mul_one, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ] at hEq
  change _ = H * ∫⁻ a, w a ∂K at hEq
  rw [hEq]
  have hW : (∫⁻ a, w a ∂K) ≤ 1 :=
    (lintegral_mono fun a ↦ canonicalSubperiodRecordedArmWeight_le_one b v (r := r) τ σ S F
      radius regularity clearance anchorCap visitorCap baseline fill j (p, a)).trans_eq
        (by simp only [lintegral_const, measure_univ, mul_one])
  exact mul_le_of_le_one_right' hW

private theorem integrable_masked_toReal_of_le {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] (mask : Set X) (f : X → ℝ≥0∞) (c : ℝ)
    (hc : 0 ≤ c) (hm : Measurable (mask.indicator (ENNReal.toReal ∘ f)))
    (h : ∀ x, f x ≤ ENNReal.ofReal c) :
    Integrable (mask.indicator (ENNReal.toReal ∘ f)) μ := by
  have h₀ (x : X) : 0 ≤ (mask.indicator (ENNReal.toReal ∘ f)) x :=
    indicator_nonneg (fun _ _ ↦ ENNReal.toReal_nonneg) x
  have h₁ (x : X) : (mask.indicator (ENNReal.toReal ∘ f)) x ≤ c :=
    (indicator_le_self' (fun _ _ ↦ ENNReal.toReal_nonneg) x).trans
      ((ENNReal.toReal_mono ENNReal.ofReal_ne_top (h x)).trans_eq (ENNReal.toReal_ofReal hc))
  exact (integrable_const c).mono_nonneg hm.aestronglyMeasurable
    (Filter.Eventually.of_forall h₀) (Filter.Eventually.of_forall h₁)

set_option maxHeartbeats 500000 in
theorem integrable_canonicalSubperiodRetainedUnary (hSide : r ≤ b.side.val ^ 2)
    (e : SubperiodFrozenMarkExterior b F) (i : {i : Fin b.particles // i ∉ F}) :
    Integrable (canonicalSubperiodRetainedUnary b v hr τ σ F radius regularity clearance
      anchorCap visitorCap baseline fill e i) volume := by
  obtain ⟨C, hC, hHeat⟩ := exists_sparseField_freeTorusHeatKernel_gaussian_bound
  let c := C / (Real.sqrt r) ^ 3
  have hc : 0 ≤ c := div_nonneg hC (pow_nonneg (Real.sqrt_nonneg _) _)
  have hH (x y : Torus b.side) : freeTorusHeatKernel b.side r x y ≤ ENNReal.ofReal c := by
    let d := torusDistance b.side x y
    have ht : 0 ≤ 8 * r := mul_nonneg (by norm_num) hr.le
    have hneg : -(d ^ 2) / (8 * r) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg d)) ht
    have hExp : Real.exp (-(d ^ 2) / (8 * r)) ≤ 1 :=
      Real.exp_le_one_iff.mpr hneg
    have hB : c * Real.exp (-(d ^ 2) / (8 * r)) ≤ c :=
      mul_le_of_le_one_right hc hExp
    exact (hHeat b.side hr hSide x y).trans (ENNReal.ofReal_le_ofReal hB)
  let g := canonicalSubperiodRetainedUnary b v hr τ σ F radius regularity clearance
    anchorCap visitorCap baseline fill e i
  let ins (x : Torus b.side) := (e, x)
  have hins : Measurable ins := measurable_const.prodMk measurable_id
  let f (p : SubperiodFrozenMarkExterior b F × Torus b.side) :=
    canonicalSubperiodRetainedUnary b v hr τ σ F radius regularity clearance
      anchorCap visitorCap baseline fill p.1 i p.2
  have hf : Measurable f :=
    measurable_canonicalSubperiodRetainedUnary b v hr τ σ F
      radius regularity clearance anchorCap visitorCap baseline fill i
  have hg : Measurable g := show Measurable (f ∘ ins) from hf.comp hins
  let P := canonicalSubperiodPairedArmFactor b v hr τ σ F radius regularity clearance
    anchorCap visitorCap baseline fill e i
  have hP (x : Torus b.side) : P x ≤ ENNReal.ofReal (c ^ 2) := by
    calc
      _ ≤ ∏ _ : Fin 2, ENNReal.ofReal c := by
        apply Finset.prod_le_prod
        intro d _
        let j : RemainingArm F := ⟨(i.val, d), i.property⟩
        have hb := canonicalSubperiodRecordedArmDensity_le_heat b v hr τ σ Finset.univ F radius regularity
          clearance anchorCap visitorCap baseline fill j (e, x)
        let a := (subperiodHalfAt e.1.1.2 d).1 ((subperiodCanonicalAssignment τ σ d).symm i.val)
        change _ ≤ freeTorusHeatKernel b.side r a x at hb
        exact hb.trans (hH a x)
      _ = _ := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ENNReal.ofReal_pow hc]
  exact integrable_masked_toReal_of_le (volume : Measure (Torus b.side))
    (canonicalSubperiodFixedAllowed b F clearance e) P (c ^ 2) (sq_nonneg c) hg hP

end
end BoseEinstein
