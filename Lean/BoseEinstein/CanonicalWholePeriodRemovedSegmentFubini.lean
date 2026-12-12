import BoseEinstein.CanonicalWholePeriodCenteredRemoval
import BoseEinstein.OpenArmWholePeriodStitchTransport
import BoseEinstein.OpenArmWholePeriodStitchedLaw

/-! Product coordinates of the deleted physical bridges, grouped by segment. -/

namespace BoseEinstein.MarkedSegment

open MeasureTheory ProbabilityTheory OAI.HardSphere OAI.HardSphere.Wiener
open scoped ENNReal

open private assembleWholePeriodPaths map_assembleWholePeriodPaths measurable_assembleWholePeriodPaths
  map_wholePeriodElementaryPinnedMeasure_reverse from BoseEinstein.OpenArmWholePeriodElementaryLaw
open private stitchProdCurry measurePreserving_stitchProdCurry from BoseEinstein.OpenArmWholePeriodStitchTransport
open private measurePreserving_stitchSplitPi from BoseEinstein.OpenArmWholePeriodStitchTransport
open private WholePeriodCollection.removedLegLabelling from BoseEinstein.CanonicalWholePeriodSegmentRemoval
open private OpenArmWholePeriodStitch.elementaryKernel OpenArmWholePeriodStitch.elementaryKernel_isFinite
  from BoseEinstein.OpenArmWholePeriodStitchedLaw

noncomputable section

private theorem map_freeLoopBranchMeasure (b : Box) (d : {t : ℝ // 0 < t}) (e : LabelledEndpoints b) :
    ((loopBranchReference b).withDensity (freeLoopBranchWeight b d.val e)).map (loopBranchPath b d.val e) =
      wholePeriodElementaryPinnedMeasure b d e := by
  have hK := freeEndpointKernel_pos_ne_top b d.property e
  unfold wholePeriodElementaryPinnedMeasure freePinnedPathLaw
  rw [smul_smul, ENNReal.mul_inv_cancel hK.1.ne' hK.2, one_smul]

/-- A chronological half-leg on the deleted sector. The first half
is read from the initial cut to the midpoint and the second half from
the midpoint to the terminal cut. -/
def removedWholePeriodHalfEndpoints (b : Box) (x y z : Configuration b)
    (s : Bool × Fin b.particles) : LabelledEndpoints ⟨1, b.side⟩ :=
  if s.1 then (fun _ ↦ x s.2, fun _ ↦ z s.2) else (fun _ ↦ z s.2, fun _ ↦ y s.2)

private theorem map_removedWholePeriodChronologicalPaths (b : Box) (d : {t : ℝ // 0 < t})
    (x y z : Configuration b) :
    ((openArmBranchChainArrayMeasure b d [] (z, x)).prod
      (openArmBranchChainArrayMeasure b d [] (z, y))).map (wholePeriodChronologicalPaths b) =
    Measure.pi (fun s ↦ wholePeriodElementaryPinnedMeasure ⟨1, b.side⟩ d
      (removedWholePeriodHalfEndpoints b x y z s)) := by
  let m₁ (i : Fin b.particles) := wholePeriodElementaryPinnedMeasure ⟨1, b.side⟩ d
    (openArmSingletonEndpoints b (z, x) i)
  let m₂ (i : Fin b.particles) := wholePeriodElementaryPinnedMeasure ⟨1, b.side⟩ d
    (openArmSingletonEndpoints b (z, y) i)
  let m₁' (i : Fin b.particles) := wholePeriodElementaryPinnedMeasure ⟨1, b.side⟩ d
    ((openArmSingletonEndpoints b (z, x) i).swap)
  let R := reverseConfigurationPath 1 b.side
  let A (p : Fin b.particles → ConfigurationPath 1 b.side) (i : Fin b.particles) := R (p i)
  have hR : Measurable R := (reverseConfigurationPath_continuous 1 b.side).measurable
  have hA : Measurable A := measurable_pi_iff.mpr fun i ↦ hR.comp (measurable_pi_apply i)
  have (i : Fin b.particles) : IsFiniteMeasure (m₁ i) := wholePeriodElementaryPinnedMeasure_isFinite _ _ _
  have (i : Fin b.particles) : IsFiniteMeasure (m₂ i) := wholePeriodElementaryPinnedMeasure_isFinite _ _ _
  have (i : Fin b.particles) : IsFiniteMeasure (m₁' i) := wholePeriodElementaryPinnedMeasure_isFinite _ _ _
  have hM (i : Fin b.particles) : (m₁ i).map R = m₁' i :=
    map_wholePeriodElementaryPinnedMeasure_reverse ⟨1, b.side⟩ d (openArmSingletonEndpoints b (z, x) i)
  have (i : Fin b.particles) : SigmaFinite ((m₁ i).map R) := by rw [hM i]; infer_instance
  have hArray : (Measure.pi m₁).map A = Measure.pi m₁' := by
    change (Measure.pi m₁).map (fun p i ↦ R (p i)) = _
    rw [Measure.pi_map_pi (fun _ ↦ hR.aemeasurable)]
    congr 1
    exact funext hM
  change ((Measure.pi (fun i ↦ (openArmCutPinnedMeasure ⟨1, b.side⟩ d [] (openArmSingletonEndpoints b (z, x) i) :
    Measure (ConfigurationPath 1 b.side)))).prod
    (Measure.pi (fun i ↦ (openArmCutPinnedMeasure ⟨1, b.side⟩ d [] (openArmSingletonEndpoints b (z, y) i) :
      Measure (ConfigurationPath 1 b.side))))).map (assembleWholePeriodPaths b ∘ Prod.map A id) = _
  simp_rw [openArmCutPinnedMeasure_nil]
  change ((Measure.pi m₁).prod (Measure.pi m₂)).map (assembleWholePeriodPaths b ∘ Prod.map A id) = _
  rw [← Measure.map_map (measurable_assembleWholePeriodPaths b) (hA.prodMap measurable_id),
    ← Measure.map_prod_map _ _ hA measurable_id, Measure.map_id, hArray, map_assembleWholePeriodPaths]
  congr 1
  funext s
  rcases s with ⟨c, i⟩
  cases c <;> rfl

set_option maxHeartbeats 1000000 in
/-- At fixed positions, the raw removed winding and noise integral is
exactly the product of all chronological singleton pinned half-bridges.
The two outer endpoint arrays need not be permutations of each other. -/
theorem wholePeriodRemovedEndpointWeight_eq_chronological (b : Box) (d : {t : ℝ // 0 < t})
    (x y z : Configuration b) {f : WholePeriodPathArray b → ℝ≥0∞} (hf : Measurable f) :
    wholePeriodRemovedEndpointWeight b d.val x y z
      (fun w ↦ f (wholePeriodChronologicalPaths b ((openArmSingletonPathEquiv b) w.1,
        (openArmSingletonPathEquiv b) w.2))) =
      ∫⁻ a, f a ∂Measure.pi (fun s ↦ wholePeriodElementaryPinnedMeasure ⟨1, b.side⟩ d
        (removedWholePeriodHalfEndpoints b x y z s)) := by
  let R := loopBranchReference b
  let H₁ := freeLoopBranchWeight b d.val (z, x)
  let H₂ := freeLoopBranchWeight b d.val (z, y)
  let A := Prod.map (loopBranchPath b d.val (z, x)) (loopBranchPath b d.val (z, y))
  let C := openArmSingletonChainCut b d []
  let W := wholePeriodChronologicalPaths b
  let g (p : ConfigurationPath b.particles b.side × ConfigurationPath b.particles b.side) :=
    f (W (C p.1, C p.2))
  let μ := wholePeriodElementaryPinnedMeasure b d (z, x)
  let ν := wholePeriodElementaryPinnedMeasure b d (z, y)
  have hA₁ := measurable_loopBranchPath_fixedEndpoints b d.val (z, x)
  have hA₂ := measurable_loopBranchPath_fixedEndpoints b d.val (z, y)
  have hC := measurable_openArmSingletonChainCut b d []
  have hW := measurable_wholePeriodChronologicalPaths b
  have hg : Measurable g := (hf.comp hW).comp (hC.prodMap hC)
  have hH₁ := measurable_freeLoopBranchWeight_fixed b d.val (z, x)
  have hH₂ := measurable_freeLoopBranchWeight_fixed b d.val (z, y)
  have hH : Measurable (fun a : LoopBranch b × LoopBranch b ↦ H₁ a.1 * H₂ a.2) :=
    (hH₁.comp measurable_fst).mul (hH₂.comp measurable_snd)
  have hGA : Measurable (fun a : LoopBranch b × LoopBranch b ↦ g (A a)) :=
    hg.comp (hA₁.prodMap hA₂)
  change (∫⁻ p, (H₁ p.1 * H₂ p.2) * g (A p) ∂(R.prod R)) = _
  calc
    _ = ∫⁻ p, g (A p) ∂(R.withDensity H₁).prod (R.withDensity H₂) := by
      rw [prod_withDensity hH₁ hH₂]
      exact (lintegral_withDensity_eq_lintegral_mul _ hH hGA).symm
    _ = ∫⁻ p, g p ∂μ.prod ν := by
      rw [← lintegral_map hg (hA₁.prodMap hA₂)]
      rw [← Measure.map_prod_map _ _ hA₁ hA₂, map_freeLoopBranchMeasure, map_freeLoopBranchMeasure]
    _ = ∫⁻ p, f (W p) ∂(μ.map C).prod (ν.map C) := by
      rw [Measure.map_prod_map _ _ hC hC]
      exact (lintegral_map (hf.comp hW) (hC.prodMap hC)).symm
    _ = ∫⁻ a, f a ∂((μ.map C).prod (ν.map C)).map W := (lintegral_map hf hW).symm
    _ = _ := by
      rw [show μ.map C = openArmBranchChainArrayMeasure b d [] (z, x) from map_openArmSingletonChains b d [] _,
        show ν.map C = openArmBranchChainArrayMeasure b d [] (z, y) from map_openArmSingletonChains b d [] _,
        map_removedWholePeriodChronologicalPaths]

private def chronologicalHalfIndex (length : ℕ) : Fin (2 * length) ≃ Bool × Fin length where
  toFun n := (decide (n.val % 2 = 0), ⟨n.val / 2, by have := n.isLt; omega⟩)
  invFun p := ⟨2 * p.2.val + if p.1 then 0 else 1, by have := p.2.isLt; split <;> omega⟩
  left_inv n := by apply Fin.ext; change 2 * (n.val / 2) + _ = n.val; split <;> simp_all <;> omega
  right_inv p := by
    rcases p with ⟨c, i⟩
    cases c with
    | false =>
      apply Prod.ext
      · change decide ((2 * i.val + 1) % 2 = 0) = false
        exact decide_eq_false (by omega)
      · apply Fin.ext
        change (2 * i.val + 1) / 2 = i.val
        omega
    | true =>
      apply Prod.ext
      · change decide ((2 * i.val + 0) % 2 = 0) = true
        exact decide_eq_true (by omega)
      · apply Fin.ext
        change (2 * i.val + 0) / 2 = i.val
        omega

/-- Number all deleted path factors by their marked segment and by
their chronological half-period index. -/
def WholePeriodCollection.segmentHalfSlots {ι : Type*} {σ : Equiv.Perm ι} {length : ℕ}
    (C : WholePeriodCollection σ length) : (C.starts × Fin (2 * length)) ≃ Bool × Fin (C.starts.card * length) :=
  ((Equiv.refl C.starts).prodCongr (chronologicalHalfIndex length)).trans
    ((Equiv.prodAssoc _ _ _).symm.trans
      (((Equiv.prodComm C.starts Bool).prodCongr (Equiv.refl (Fin length))).trans
        ((Equiv.prodAssoc _ _ _).trans ((Equiv.refl Bool).prodCongr
          (C.removedLegEquiv.trans (WholePeriodCollection.removedLegLabelling C).symm)))))

@[simp] theorem WholePeriodCollection.segmentHalfSlots_apply {ι : Type*} {σ : Equiv.Perm ι}
    {length : ℕ} (C : WholePeriodCollection σ length) (s : C.starts) (n : Fin (2 * length)) :
    C.segmentHalfSlots (s, n) =
      (decide (n.val % 2 = 0), C.legIndex s ⟨n.val / 2, by have := n.isLt; omega⟩) := rfl

set_option maxHeartbeats 1000000 in
/-- Conditional on the physical joint positions, all the deleted
bridge factors and the test weights separate by marked segment. -/
theorem wholePeriodRemovedEndpointWeight_eq_segmentPieces {ι : Type*} {σ : Equiv.Perm ι} {length : ℕ}
    (C : WholePeriodCollection σ length) (L : SideLength) (d : {t : ℝ // 0 < t})
    (x y z : Configuration ⟨C.starts.card * length, L⟩)
    {f : C.starts → (Fin (2 * length) → ConfigurationPath 1 L) → ℝ≥0∞} (hf : ∀ s, Measurable (f s)) :
    let B : Box := ⟨C.starts.card * length, L⟩
    wholePeriodRemovedEndpointWeight B d.val x y z (fun w ↦
      let paths := wholePeriodChronologicalPaths B ((openArmSingletonPathEquiv B) w.1,
        (openArmSingletonPathEquiv B) w.2)
      ∏ s : C.starts, f s (fun n ↦ paths (C.segmentHalfSlots (s, n)))) =
    ∏ s : C.starts, ∫⁻ a, f s a ∂Measure.pi (fun n ↦ wholePeriodElementaryPinnedMeasure ⟨1, L⟩ d
      (removedWholePeriodHalfEndpoints B x y z (C.segmentHalfSlots (s, n)))) := by
  intro B
  let μ (q : Bool × Fin B.particles) := wholePeriodElementaryPinnedMeasure ⟨1, L⟩ d
    (removedWholePeriodHalfEndpoints B x y z q)
  let G (p : WholePeriodPathArray B) := ∏ s : C.starts, f s (fun n ↦ p (C.segmentHalfSlots (s, n)))
  have hG : Measurable G := Finset.measurable_fun_prod _ fun s _ ↦
    (hf s).comp (measurable_pi_iff.mpr fun n ↦ measurable_pi_apply (C.segmentHalfSlots (s, n)))
  rw [wholePeriodRemovedEndpointWeight_eq_chronological B d x y z hG]
  let E := C.segmentHalfSlots
  let F := MeasurableEquiv.piCongrLeft (fun _ : Bool × Fin B.particles ↦ ConfigurationPath 1 L) E
  let m (p : C.starts × Fin (2 * length)) := μ (E p)
  have (q : Bool × Fin B.particles) : IsFiniteMeasure (μ q) := wholePeriodElementaryPinnedMeasure_isFinite _ _ _
  have hm (p : C.starts × Fin (2 * length)) : IsFiniteMeasure (m p) := inferInstanceAs (IsFiniteMeasure (μ (E p)))
  let K := stitchProdCurry C.starts (Fin (2 * length)) (ConfigurationPath 1 L)
  have hP := (measurePreserving_stitchProdCurry m).comp ((measurePreserving_piCongrLeft μ E).symm F)
  let H (p : C.starts → Fin (2 * length) → ConfigurationPath 1 L) := ∏ s : C.starts, f s (p s)
  have hH : Measurable H := Finset.measurable_fun_prod _ fun s _ ↦ (hf s).comp (measurable_pi_apply s)
  have hRead (p : WholePeriodPathArray B) : G p = H (K (F.symm p)) := by
    unfold G H K stitchProdCurry
    apply Finset.prod_congr rfl
    intro s _
    rfl
  simp_rw [hRead]
  rw [show (∫⁻ p, H (K (F.symm p)) ∂Measure.pi μ) = _ from hP.lintegral_comp hH]
  exact lintegral_fintype_prod_ennreal _ f hf

namespace WholePeriodCollection

variable {N length : ℕ} {σ : Equiv.Perm (Fin N)} (C : WholePeriodCollection σ length)

abbrev PositionIndex := Fin N ⊕ Fin (C.starts.card * length)

/-- An even vertex is an original outer cut label. An odd vertex is
the midpoint of one specific removed leg. -/
def segmentVertex (s : C.starts) (i : Fin (2 * length + 1)) : C.PositionIndex :=
  if h : i.val % 2 = 0 then .inl ((σ ^ (i.val / 2)) s.val)
  else .inr (C.legIndex s ⟨i.val / 2, by have := i.isLt; omega⟩)

def internalVertex (p : C.starts × Fin (2 * length - 1)) : C.PositionIndex :=
  C.segmentVertex p.1 ⟨p.2.val + 1, by have := p.2.isLt; omega⟩

private theorem legIndex_injective : Function.Injective (fun p : C.starts × Fin length ↦ C.legIndex p.1 p.2) :=
  (C.removedLegEquiv.trans (WholePeriodCollection.removedLegLabelling C).symm).injective

theorem internalVertex_injective : Function.Injective C.internalVertex := by
  rintro ⟨s, i⟩ ⟨u, j⟩ h
  have hi := i.isLt
  have hj := j.isLt
  let i₀ : Fin length := ⟨(i.val + 1) / 2, by omega⟩
  let j₀ : Fin length := ⟨(j.val + 1) / 2, by omega⟩
  by_cases h₁ : (i.val + 1) % 2 = 0 <;> by_cases h₂ : (j.val + 1) % 2 = 0
  · have hPower : (σ ^ i₀.val) s.val = (σ ^ j₀.val) u.val := by
      simpa only [internalVertex, segmentVertex, h₁, h₂, dite_true, Sum.inl.injEq] using h
    have hPair := @C.leg_injective (s, i₀) (u, j₀) hPower
    have hVal : (i.val + 1) / 2 = (j.val + 1) / 2 := congrArg (fun p ↦ p.2.val) hPair
    have hs : s = u := congrArg (fun p : C.starts × Fin length ↦ p.1) hPair
    have hij : i.val = j.val := by omega
    exact Prod.ext hs (Fin.ext hij)
  · simp [internalVertex, segmentVertex, h₁, h₂] at h
  · simp [internalVertex, segmentVertex, h₁, h₂] at h
  · have hIndex : C.legIndex s i₀ = C.legIndex u j₀ := by
      simpa only [internalVertex, segmentVertex, h₁, h₂, dite_false, Sum.inr.injEq] using h
    have hPair : (s, i₀) = (u, j₀) := C.legIndex_injective hIndex
    have hVal : (i.val + 1) / 2 = (j.val + 1) / 2 := congrArg (fun p ↦ p.2.val) hPair
    have hs : s = u := congrArg (fun p : C.starts × Fin length ↦ p.1) hPair
    have hij : i.val = j.val := by omega
    exact Prod.ext hs (Fin.ext hij)

/-- The remaining cut positions include each exposed segment endpoint.
An endpoint shared by two selected segments stays a single variable. -/
def Exposed := ((Set.range C.internalVertex)ᶜ : Set C.PositionIndex)

noncomputable instance : Fintype C.Exposed := Fintype.ofFinite _

private theorem internal_even_leg {x : Fin N} (h : Sum.inl x ∈ Set.range C.internalVertex) :
    ∃ s : C.starts, ∃ j : Fin length, 0 < j.val ∧ (σ ^ j.val) s.val = x := by
  obtain ⟨⟨s, j⟩, hj⟩ := h
  have hjlt := j.isLt
  by_cases hEven : (j.val + 1) % 2 = 0
  · let i : Fin length := ⟨(j.val + 1) / 2, by omega⟩
    have hi : 0 < (j.val + 1) / 2 := by omega
    exact ⟨s, i, hi, Sum.inl.inj (show Sum.inl _ = Sum.inl x by
        simpa only [internalVertex, segmentVertex, hEven, dite_true] using hj)⟩
  · simp [internalVertex, segmentVertex, hEven] at hj

theorem start_exposed (s : C.starts) : Sum.inl s.val ∈ C.Exposed := by
  intro h
  obtain ⟨u, j, hj, he⟩ := C.internal_even_leg h
  let i : Fin length := ⟨0, C.length_pos⟩
  have hPower : (σ ^ j.val) u.val = (σ ^ i.val) s.val := he.trans (by simp [i])
  have hPair := @C.leg_injective (u, j) (s, i) hPower
  have h0 : j.val = 0 := congrArg (fun p ↦ p.2.val) hPair
  omega

theorem terminal_exposed (s : C.starts) : Sum.inl ((σ ^ length) s.val) ∈ C.Exposed := by
  intro h
  obtain ⟨u, j, hj, he⟩ := C.internal_even_leg h
  let i : Fin length := ⟨length - 1, by have := C.length_pos; omega⟩
  let j' : Fin length := ⟨j.val - 1, by have := j.isLt; omega⟩
  have hPower : (σ ^ j'.val) u.val = (σ ^ i.val) s.val := by
    apply σ.injective
    rw [← Equiv.Perm.mul_apply, ← Equiv.Perm.mul_apply, ← pow_succ', ← pow_succ']
    simpa only [i, j', show j.val - 1 + 1 = j.val by omega,
      show length - 1 + 1 = length by have := C.length_pos; omega] using he
  have hPair := @C.leg_injective (u, j') (s, i) hPower
  have hVal : j.val - 1 = length - 1 := congrArg (fun p ↦ p.2.val) hPair
  have := j.isLt
  omega

private theorem bathLabel_not_removed (i : Fin (N - C.starts.card * length)) :
    C.labelSplit (.inl i) ∉ C.removedLegs := by
  classical
  let D := (C.removedLegs : Set (Fin N))
  have hcard : Fintype.card (Dᶜ : Set (Fin N)) = N - C.starts.card * length := by
    have h := Fintype.card_congr (Equiv.Set.sumCompl D)
    rw [Fintype.card_sum, Fintype.card_fin,
      show Fintype.card D = C.starts.card * length by simp [D]] at h
    omega
  exact ((Fintype.equivFinOfCardEq hcard).symm i).property

theorem bathStart_exposed (i : Fin (N - C.starts.card * length)) :
    Sum.inl (C.labelSplit (.inl i)) ∈ C.Exposed := by
  intro h
  obtain ⟨s, j, _, hj⟩ := C.internal_even_leg h
  exact C.bathLabel_not_removed i (C.mem_removedLegs.mpr ⟨s, j, hj⟩)

theorem bathTerminal_exposed (i : Fin (N - C.starts.card * length)) :
    Sum.inl (σ (C.labelSplit (.inl i))) ∈ C.Exposed := by
  intro h
  obtain ⟨s, j, hj, he⟩ := C.internal_even_leg h
  let j' : Fin length := ⟨j.val - 1, by have := j.isLt; omega⟩
  have hLeg : (σ ^ j'.val) s.val = C.labelSplit (.inl i) := σ.injective (by
    rw [← Equiv.Perm.mul_apply, ← pow_succ']
    simpa only [j', show j.val - 1 + 1 = j.val by omega] using he)
  exact C.bathLabel_not_removed i (C.mem_removedLegs.mpr ⟨s, j', hLeg⟩)

private def vertexSplit : (C.starts × Fin (2 * length - 1)) ⊕ C.Exposed ≃ C.PositionIndex :=
  ((Equiv.ofInjective _ C.internalVertex_injective).sumCongr (Equiv.refl _)).trans (Equiv.Set.sumCompl _)

@[simp] private theorem vertexSplit_inl (p : C.starts × Fin (2 * length - 1)) :
    C.vertexSplit (.inl p) = C.internalVertex p := rfl

@[simp] private theorem vertexSplit_inr (p : C.Exposed) : C.vertexSplit (.inr p) = p.val := rfl

abbrev JointArray (L : SideLength) := C.starts → Fin (2 * length - 1) → Configuration ⟨1, L⟩

abbrev ExposedArray (L : SideLength) := C.Exposed → Torus L

private def jointCoordinates (L : SideLength) :
    (C.starts × Fin (2 * length - 1) → Torus L) ≃ᵐ C.JointArray L :=
  (MeasurableEquiv.piCongrRight (fun _ : C.starts × Fin (2 * length - 1) ↦
    (MeasurableEquiv.funUnique (Fin 1) (Torus L)).symm)).trans
      (stitchProdCurry C.starts (Fin (2 * length - 1)) (Configuration ⟨1, L⟩))

private theorem measurePreserving_jointCoordinates (L : SideLength) :
    MeasurePreserving (C.jointCoordinates L) (Measure.pi fun _ ↦ (volume : Measure (Torus L)))
      (Measure.pi fun _ : C.starts ↦ Measure.pi fun _ : Fin (2 * length - 1) ↦
        (volume : Measure (Configuration ⟨1, L⟩))) := by
  let F := (MeasurableEquiv.funUnique (Fin 1) (Torus L)).symm
  have hF : MeasurePreserving F (volume : Measure (Torus L)) (volume : Measure (Configuration ⟨1, L⟩)) :=
    (volume_preserving_funUnique (Fin 1) (Torus L)).symm _
  have hPi : MeasurePreserving (MeasurableEquiv.piCongrRight (fun _ : C.starts × Fin (2 * length - 1) ↦ F))
      (Measure.pi fun _ ↦ (volume : Measure (Torus L)))
      (Measure.pi fun _ ↦ (volume : Measure (Configuration ⟨1, L⟩))) := by
    refine ⟨(MeasurableEquiv.piCongrRight _).measurable, ?_⟩
    change (Measure.pi (fun _ : C.starts × Fin (2 * length - 1) ↦ (volume : Measure (Torus L)))).map
      (fun y p ↦ F (y p)) = _
    rw [Measure.pi_map_pi (fun _ ↦ hF.measurable.aemeasurable)]
    exact congrArg Measure.pi (funext fun _ ↦ hF.map_eq)
  exact (measurePreserving_stitchProdCurry (fun _ : C.starts × Fin (2 * length - 1) ↦
    (volume : Measure (Configuration ⟨1, L⟩)))).comp hPi

/-- Separate all independent strict joints from the endpoints shared
by the bath or by successive marked segments. -/
def endpointRecords (L : SideLength) :
    (Configuration ⟨N, L⟩ × Configuration ⟨C.starts.card * length, L⟩) ≃ᵐ
      C.JointArray L × C.ExposedArray L :=
  ((splitPi (Equiv.refl C.PositionIndex) (A := Torus L)).symm.trans (splitPi C.vertexSplit)).trans
    ((C.jointCoordinates L).prodCongr (MeasurableEquiv.refl _))

theorem measurePreserving_endpointRecords (L : SideLength) :
    MeasurePreserving (C.endpointRecords L)
      ((volume : Measure (Configuration ⟨N, L⟩)).prod (volume : Measure (Configuration ⟨C.starts.card * length, L⟩)))
      ((Measure.pi fun _ : C.starts ↦ Measure.pi fun _ : Fin (2 * length - 1) ↦
        (volume : Measure (Configuration ⟨1, L⟩))).prod (Measure.pi fun _ ↦ (volume : Measure (Torus L)))) := by
  let μ : Measure (Torus L) := volume
  let E := splitPi (Equiv.refl C.PositionIndex) (A := Torus L)
  have hE := (measurePreserving_splitPi μ (Equiv.refl C.PositionIndex)).symm E
  have hV := measurePreserving_stitchSplitPi C.vertexSplit (fun _ ↦ μ)
  exact ((C.measurePreserving_jointCoordinates L).prod (MeasurePreserving.id _)).comp (hV.comp hE)

private def readPosition {L : SideLength}
    (p : Configuration ⟨N, L⟩ × Configuration ⟨C.starts.card * length, L⟩) : C.PositionIndex → Torus L :=
  Sum.elim p.1 p.2

private theorem readPosition_eq {L : SideLength}
    (p : Configuration ⟨N, L⟩ × Configuration ⟨C.starts.card * length, L⟩) :
    (splitPi (Equiv.refl C.PositionIndex) (A := Torus L)).symm p = C.readPosition p := by
  apply (splitPi (Equiv.refl C.PositionIndex)).injective
  rw [MeasurableEquiv.apply_symm_apply]
  apply Prod.ext <;> funext i <;>
    simp only [splitPi_fst_apply, splitPi_snd_apply, Equiv.refl_apply, readPosition, Sum.elim_inl, Sum.elim_inr]

theorem endpointRecords_joint {L : SideLength} (p : Configuration ⟨N, L⟩ × Configuration ⟨C.starts.card * length, L⟩)
    (s : C.starts) (i : Fin (2 * length - 1)) :
    (C.endpointRecords L p).1 s i 0 = C.readPosition p (C.internalVertex (s, i)) := by
  change (splitPi C.vertexSplit ((splitPi (Equiv.refl C.PositionIndex) (A := Torus L)).symm p)).1 (s, i) = _
  rw [splitPi_fst_apply, vertexSplit_inl, readPosition_eq]

theorem endpointRecords_exposed {L : SideLength} (p : Configuration ⟨N, L⟩ × Configuration ⟨C.starts.card * length, L⟩)
    (s : C.Exposed) : (C.endpointRecords L p).2 s = C.readPosition p s.val := by
  change (splitPi C.vertexSplit ((splitPi (Equiv.refl C.PositionIndex) (A := Torus L)).symm p)).2 s = _
  rw [splitPi_snd_apply, vertexSplit_inr, readPosition_eq]

/-- Outer endpoint pins of one full segment, retaining the shared vertex when two segments touch. -/
def segmentEndpoints {L : SideLength} (z : C.ExposedArray L) (s : C.starts) : LabelledEndpoints ⟨1, L⟩ :=
  (fun _ ↦ z ⟨.inl s.val, C.start_exposed s⟩,
    fun _ ↦ z ⟨.inl ((σ ^ length) s.val), C.terminal_exposed s⟩)

/-- The two retained bath configurations, evaluated at the original cuts. -/
def bathEndpoints {L : SideLength} (z : C.ExposedArray L) : LabelledEndpoints ⟨N - C.starts.card * length, L⟩ :=
  (fun i ↦ z ⟨.inl (C.labelSplit (.inl i)), C.bathStart_exposed i⟩,
    fun i ↦ z ⟨.inl (σ (C.labelSplit (.inl i))), C.bathTerminal_exposed i⟩)

theorem bathEndpoints_endpointRecords (b : Box) {σ : Equiv.Perm (Fin b.particles)}
    (C : WholePeriodCollection σ length)
    (p : Configuration b × Configuration (b.withParticles (C.starts.card * length))) :
    let E := splitCycleConfiguration b C.labelSplit
    C.bathEndpoints (C.endpointRecords b.side p).2 = ((E p.1).1, (E (relabelConfiguration b σ p.1)).1) := by
  intro E
  apply Prod.ext
  · funext i
    change (C.endpointRecords b.side p).2 ⟨.inl (C.labelSplit (.inl i)), C.bathStart_exposed i⟩ = _
    rw [C.endpointRecords_exposed]
    exact congrFun (splitCycleConfiguration_fst b C.labelSplit p.1).symm i
  · funext i
    change (C.endpointRecords b.side p).2 ⟨.inl (σ (C.labelSplit (.inl i))), C.bathTerminal_exposed i⟩ = _
    rw [C.endpointRecords_exposed]
    simpa only [readPosition, Sum.elim_inl, restrictConfiguration, Function.comp_apply, relabelConfiguration_apply] using
      congrFun (splitCycleConfiguration_fst b C.labelSplit (relabelConfiguration b σ p.1)).symm i

private theorem flatVertex_endpointRecords {L : SideLength}
    (p : Configuration ⟨N, L⟩ × Configuration ⟨C.starts.card * length, L⟩) (s : C.starts)
    (i : Fin ((2 * length - 1) + 2)) :
    let r := C.endpointRecords L p
    openArmFlatVertex ⟨1, L⟩ (C.segmentEndpoints r.2 s) (r.1 s) i 0 =
      C.readPosition p (C.segmentVertex s (i.cast (by have := C.length_pos; omega))) := by
  intro r
  have hi := i.isLt
  unfold openArmFlatVertex
  by_cases h₀ : i.val = 0
  · rw [dite_eq_left h₀]
    have hV : C.segmentVertex s (i.cast (by have := C.length_pos; omega)) = .inl s.val := by
      simp [segmentVertex, h₀]
    rw [hV]
    exact C.endpointRecords_exposed p ⟨.inl s.val, C.start_exposed s⟩
  · rw [dite_eq_right h₀]
    by_cases hj : i.val < (2 * length - 1) + 1
    · rw [dite_eq_left hj]
      have hV : C.internalVertex (s, ⟨i.val - 1, by omega⟩) =
          C.segmentVertex s (i.cast (by have := C.length_pos; omega)) := by
        unfold internalVertex
        congr 1
        apply Fin.ext
        simp
        omega
      rw [← hV]
      exact C.endpointRecords_joint p s _
    · rw [dite_eq_right hj]
      have hI : i.val = 2 * length := by have := C.length_pos; omega
      have hEven : (2 * length) % 2 = 0 := by omega
      have hHalf : (2 * length) / 2 = length := by omega
      have hV : C.segmentVertex s (i.cast (by have := C.length_pos; omega)) = .inl ((σ ^ length) s.val) := by
        simp [segmentVertex, hI, hEven, hHalf]
      rw [hV]
      exact C.endpointRecords_exposed p ⟨.inl ((σ ^ length) s.val), C.terminal_exposed s⟩

theorem removedHalfEndpoints_eq_flatVertices (b : Box) {σ : Equiv.Perm (Fin b.particles)}
    (C : WholePeriodCollection σ length)
    (p : Configuration b × Configuration (b.withParticles (C.starts.card * length)))
    (s : C.starts) (n : Fin (2 * length)) :
    let D := b.withParticles (C.starts.card * length)
    let E := splitCycleConfiguration b C.labelSplit
    let r := C.endpointRecords b.side p
    let i : Fin ((2 * length - 1) + 1) := n.cast (by have := C.length_pos; omega)
    removedWholePeriodHalfEndpoints D (E p.1).2 (E (relabelConfiguration b σ p.1)).2 p.2
      (C.segmentHalfSlots (s, n)) =
    (openArmFlatVertex ⟨1, b.side⟩ (C.segmentEndpoints r.2 s) (r.1 s) i.castSucc,
      openArmFlatVertex ⟨1, b.side⟩ (C.segmentEndpoints r.2 s) (r.1 s) i.succ) := by
  intro D E r i
  have hn := n.isLt
  let j : Fin length := ⟨n.val / 2, by omega⟩
  have hL : C.labelSplit (.inr (C.legIndex s j)) = (σ ^ j.val) s.val := C.labelSplit_legIndex s j
  have h₁ := C.flatVertex_endpointRecords p s i.castSucc
  have h₂ := C.flatVertex_endpointRecords p s i.succ
  have hFirst : i.castSucc.val = n.val := rfl
  have hNext : i.succ.val = n.val + 1 := rfl
  rw [segmentHalfSlots_apply]
  by_cases h : n.val % 2 = 0
  · have h' : (n.val + 1) % 2 ≠ 0 := by omega
    have hHalf : (n.val + 1) / 2 = n.val / 2 := by omega
    apply Prod.ext <;> funext u <;> rw [Subsingleton.elim u 0, removedWholePeriodHalfEndpoints] <;> simp only [h, decide_true, ite_true]
    · rw [h₁]; simp only [segmentVertex, Fin.val_cast, hFirst, h, dite_true, readPosition, Sum.elim_inl]
      rw [splitCycleConfiguration_snd]
      exact congrArg p.1 hL
    · rw [h₂]; simp only [segmentVertex, Fin.val_cast, hNext, h', dite_false, hHalf, readPosition, Sum.elim_inr]
  · have h' : (n.val + 1) % 2 = 0 := by omega
    have hHalf : (n.val + 1) / 2 = n.val / 2 + 1 := by omega
    apply Prod.ext <;> funext u <;> rw [Subsingleton.elim u 0, removedWholePeriodHalfEndpoints] <;> simp only [h, decide_false, Bool.false_eq_true, ite_false]
    · rw [h₁]; simp only [segmentVertex, Fin.val_cast, hFirst, h, dite_false, readPosition, Sum.elim_inr]
    · rw [h₂]; simp only [segmentVertex, Fin.val_cast, hNext, h', dite_true, hHalf, readPosition, Sum.elim_inl,
        pow_succ', Equiv.Perm.mul_apply]
      rw [splitCycleConfiguration_snd]
      simpa only [restrictConfiguration, Function.comp_apply, relabelConfiguration_apply] using
        congrArg (fun i ↦ p.1 (σ i)) hL

end WholePeriodCollection

private def chainJointVolume (L : SideLength) (length : ℕ) :
    Measure (Fin (2 * length - 1) → Configuration ⟨1, L⟩) :=
  Measure.pi (fun _ ↦ volume)

private instance (L : SideLength) (length : ℕ) : IsFiniteMeasure (chainJointVolume L length) := by
  unfold chainJointVolume
  infer_instance

private def chainPieceEndpoints (L : SideLength) {length : ℕ} (hLength : 0 < length)
    (e : LabelledEndpoints ⟨1, L⟩) (z : Fin (2 * length - 1) → Configuration ⟨1, L⟩)
    (n : Fin (2 * length)) : LabelledEndpoints ⟨1, L⟩ :=
  let i : Fin ((2 * length - 1) + 1) := n.cast (by omega)
  (openArmFlatVertex ⟨1, L⟩ e z i.castSucc, openArmFlatVertex ⟨1, L⟩ e z i.succ)

private theorem measurable_chainPieceEndpoints (L : SideLength) {length : ℕ} (hLength : 0 < length)
    (n : Fin (2 * length)) :
    Measurable (fun p : LabelledEndpoints ⟨1, L⟩ × (Fin (2 * length - 1) → Configuration ⟨1, L⟩) ↦
      chainPieceEndpoints L hLength p.1 p.2 n) := by
  let B : Box := ⟨1, L⟩
  have h (i : Fin ((2 * length - 1) + 2)) :
      Measurable (fun p : LabelledEndpoints B × (Fin (2 * length - 1) → Configuration B) ↦
        openArmFlatVertex B p.1 p.2 i) := by
    unfold openArmFlatVertex
    split
    · exact measurable_fst.fst
    · split
      · exact (measurable_pi_apply _).comp measurable_snd
      · exact measurable_fst.snd
  exact (h _).prodMk (h _)

private def chainPieceKernel (L : SideLength) (d : {t : ℝ // 0 < t}) {length : ℕ} (hLength : 0 < length) :
    Kernel (LabelledEndpoints ⟨1, L⟩ × (Fin (2 * length - 1) → Configuration ⟨1, L⟩))
      (Fin (2 * length) → ConfigurationPath 1 L) := by
  let B : Box := ⟨1, L⟩
  let P := LabelledEndpoints B × (Fin (2 * length - 1) → Configuration B)
  let Ψ (n : Fin (2 * length)) :=
    (OpenArmWholePeriodStitch.elementaryKernel B d).comap (fun p : P ↦ chainPieceEndpoints L hLength p.1 p.2 n)
      (measurable_chainPieceEndpoints L hLength n)
  let _ := OpenArmWholePeriodStitch.elementaryKernel_isFinite B d
  have (n : Fin (2 * length)) : IsFiniteKernel (Ψ n) := Kernel.IsFiniteKernel.comap _ _
  exact openArmFiniteProductKernel Ψ

private instance chainPieceKernel_isFinite (L : SideLength) (d : {t : ℝ // 0 < t}) {length : ℕ}
    (hLength : 0 < length) : IsFiniteKernel (chainPieceKernel L d hLength) := by
  unfold chainPieceKernel
  infer_instance

private theorem chainPieceKernel_apply (L : SideLength) (d : {t : ℝ // 0 < t}) {length : ℕ}
    (hLength : 0 < length) (e : LabelledEndpoints ⟨1, L⟩)
    (z : Fin (2 * length - 1) → Configuration ⟨1, L⟩) :
    chainPieceKernel L d hLength (e, z) = Measure.pi (fun n ↦
      wholePeriodElementaryPinnedMeasure ⟨1, L⟩ d (chainPieceEndpoints L hLength e z n)) := rfl

/-- Full unnormalized pinned mass of a segment, evaluated on its
chronological half paths after all strict internal joints are integrated. -/
def wholePeriodSegmentJointMass (L : SideLength) (d : {t : ℝ // 0 < t}) {length : ℕ} (hLength : 0 < length)
    (e : LabelledEndpoints ⟨1, L⟩) (f : (Fin (2 * length) → ConfigurationPath 1 L) → ℝ≥0∞) : ℝ≥0∞ :=
  ∫⁻ z, ∫⁻ a, f a ∂chainPieceKernel L d hLength (e, z) ∂chainJointVolume L length

set_option maxHeartbeats 1800000 in
/-- Regroup the entire removed endpoint integral into the independent one-segment
joint masses. A measurable bath weight of the two retained endpoint arrays can
be pulled through because every one of its coordinates is exposed. -/
theorem lintegral_wholePeriodRemovedEndpointWeight_eq_segmentJointMasses (b : Box)
    (d : {t : ℝ // 0 < t}) {length : ℕ} {σ : Equiv.Perm (Fin b.particles)}
    (C : WholePeriodCollection σ length)
    {bath : LabelledEndpoints (b.withParticles (b.particles - C.starts.card * length)) → ℝ≥0∞}
    (hBath : Measurable bath)
    {f : C.starts → (Fin (2 * length) → ConfigurationPath 1 b.side) → ℝ≥0∞} (hf : ∀ s, Measurable (f s)) :
    let B := b.withParticles (C.starts.card * length)
    let E := splitCycleConfiguration b C.labelSplit
    let F (w : ConfigurationPath B.particles b.side × ConfigurationPath B.particles b.side) :=
      let paths := wholePeriodChronologicalPaths B ((openArmSingletonPathEquiv B) w.1,
        (openArmSingletonPathEquiv B) w.2)
      ∏ s : C.starts, f s (fun n ↦ paths (C.segmentHalfSlots (s, n)))
    (∫⁻ y : Configuration b, let y' := E (relabelConfiguration b σ y)
      bath ((E y).1, y'.1) * ∫⁻ z, wholePeriodRemovedEndpointWeight B d.val (E y).2 y'.2 z F) =
      ∫⁻ x : C.ExposedArray b.side,
        bath (C.bathEndpoints x) * ∏ s : C.starts,
          wholePeriodSegmentJointMass b.side d C.length_pos (C.segmentEndpoints x s) (f s)
        ∂Measure.pi (fun _ ↦ (volume : Measure (Torus b.side))) := by
  intro B E F
  let L := b.side
  let R := C.endpointRecords L
  let μ := Measure.pi (fun _ : C.starts ↦ chainJointVolume L length)
  let ν : Measure (C.ExposedArray L) := Measure.pi (fun _ ↦ (volume : Measure (Torus L)))
  let _ : IsFiniteMeasure μ := by dsimp only [μ]; infer_instance
  let _ : IsFiniteMeasure ν := by dsimp only [ν]; infer_instance
  let H (q : C.JointArray L × C.ExposedArray L) (s : C.starts) :=
    ∫⁻ a, f s a ∂chainPieceKernel L d C.length_pos (C.segmentEndpoints q.2 s, q.1 s)
  have hH (s : C.starts) : Measurable (fun q ↦ H q s) := by
    let Z := C.JointArray L × C.ExposedArray L
    let p (q : Z) := (C.segmentEndpoints q.2 s, q.1 s)
    have h₁ : Measurable (fun q : Z ↦ (C.segmentEndpoints q.2 s).1) :=
      measurable_pi_iff.mpr fun _ ↦
        (measurable_pi_apply (⟨.inl s.val, C.start_exposed s⟩ : C.Exposed)).comp measurable_snd
    have h₂ : Measurable (fun q : Z ↦ (C.segmentEndpoints q.2 s).2) :=
      measurable_pi_iff.mpr fun _ ↦
        (measurable_pi_apply (⟨.inl ((σ ^ length) s.val), C.terminal_exposed s⟩ : C.Exposed)).comp measurable_snd
    have hp : Measurable p := (h₁.prodMk h₂).prodMk ((measurable_pi_apply s).comp measurable_fst)
    exact ((hf s).lintegral_kernel (κ := chainPieceKernel L d C.length_pos)).comp hp
  have hB : Measurable (fun x : C.ExposedArray L ↦ bath (C.bathEndpoints x)) := hBath.comp
    ((measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _).prodMk
      (measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _))
  let G (q : C.JointArray L × C.ExposedArray L) := bath (C.bathEndpoints q.2) * ∏ s : C.starts, H q s
  have hG : Measurable G := (hB.comp measurable_snd).mul (Finset.measurable_fun_prod _ fun s _ ↦ hH s)
  have hBrief (y : Configuration b) (z : Configuration B) :
      (∏ s : C.starts, H (R (y, z)) s) =
        wholePeriodRemovedEndpointWeight B d.val (E y).2 (E (relabelConfiguration b σ y)).2 z F := by
    rw [wholePeriodRemovedEndpointWeight_eq_segmentPieces C L d _ _ _ hf]
    apply Finset.prod_congr rfl
    intro s _
    simp only [H, chainPieceKernel_apply]
    congr 2
    funext n
    exact congrArg (wholePeriodElementaryPinnedMeasure ⟨1, L⟩ d)
      (C.removedHalfEndpoints_eq_flatVertices b (y, z) s n).symm
  have hSplit : MeasurePreserving R ((volume : Measure (Configuration b)).prod volume) (μ.prod ν) :=
    C.measurePreserving_endpointRecords L
  have hGR : Measurable (G ∘ R) := hG.comp R.measurable
  calc
    _ = ∫⁻ y : Configuration b, ∫⁻ z : Configuration B, G (R (y, z)) := by
      apply lintegral_congr
      intro y
      have hh : Measurable (fun z : Configuration B ↦ ∏ s : C.starts, H (R (y, z)) s) :=
        (Finset.measurable_fun_prod _ fun s _ ↦ hH s).comp (R.measurable.comp (measurable_const.prodMk measurable_id))
      simp_rw [← hBrief]
      rw [← lintegral_const_mul _ hh]
      exact lintegral_congr (fun z ↦ congrArg (fun q ↦ bath q * ∏ s, H (R (y, z)) s)
        (C.bathEndpoints_endpointRecords b (y, z)).symm)
    _ = ∫⁻ p, (G ∘ R) p ∂(volume : Measure (Configuration b)).prod (volume : Measure (Configuration B)) :=
      (lintegral_prod _ hGR.aemeasurable).symm
    _ = ∫⁻ q, G q ∂μ.prod ν := hSplit.lintegral_comp hG
    _ = _ := by
      rw [lintegral_prod_symm' G hG]
      apply lintegral_congr
      intro x
      have hSec (s : C.starts) : Measurable (fun y ↦ H (y, x) s) := (hH s).comp measurable_prodMk_right
      have hProd : Measurable (fun y ↦ ∏ s : C.starts, H (y, x) s) :=
        Finset.measurable_fun_prod _ fun s _ ↦ hSec s
      change (∫⁻ y, bath (C.bathEndpoints x) * (∏ s : C.starts, H (y, x) s) ∂μ) = _
      rw [lintegral_const_mul _ hProd]
      congr 1
      exact lintegral_fintype_prod_ennreal (fun _ : C.starts ↦ chainJointVolume L length)
        (fun s y ↦ ∫⁻ a, f s a ∂chainPieceKernel L d C.length_pos (C.segmentEndpoints x s, y))
        (fun s ↦ ((hf s).lintegral_kernel (κ := chainPieceKernel L d C.length_pos)).comp measurable_prodMk_left)

private theorem openArmPieceCoordinates_read (b : Box) (n : ℕ) (p : OpenArmChainSample b n)
    (i : Fin (n + 1)) :
    openArmPieceCoordinates b n (openArmChainFlatten b n p).2 i = openArmChainPiece b n p i := by
  induction n with
  | zero =>
      have hi : i = 0 := Fin.ext (by have h := i.isLt; omega)
      subst i
      rfl
  | succ n ih =>
      let E := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 2) ↦ ConfigurationPath b.particles b.side) 0
      let q := openArmChainFlatten b n p.2.2
      let a := (p.2.1, openArmPieceCoordinates b n q.2)
      have hE := E.apply_symm_apply a
      refine Fin.cases ?_ (fun j ↦ ?_) i
      · exact congrArg Prod.fst hE
      · have h := congrArg (fun z ↦ z.2 j) hE
        change E.symm a ((0 : Fin (n + 2)).succAbove j) = _ at h
        change E.symm a j.succ = openArmChainPiece b n p.2.2 j
        simpa only [Fin.succAbove_zero] using h.trans (ih p.2.2 j)

private theorem openArmFlatVertex_reindex (b : Box) (e : LabelledEndpoints b) {m n : ℕ}
    (h : m = n) (z : Fin m → Configuration b) (i : Fin (m + 2)) :
    openArmFlatVertex b e (fun j : Fin n ↦ z (j.cast h.symm)) (i.cast (congrArg (· + 2) h)) =
      openArmFlatVertex b e z i := by
  subst n
  rfl

set_option maxHeartbeats 1800000 in
/-- The endpoint Fubini mass is the usual physical pinned-chain
integral through equally spaced half-period cuts. -/
theorem wholePeriodSegmentJointMass_eq_pinnedChain (L : SideLength) (d : {t : ℝ // 0 < t})
    {length : ℕ} (hLength : 0 < length) (e : LabelledEndpoints ⟨1, L⟩)
    {f : (Fin (2 * length) → ConfigurationPath 1 L) → ℝ≥0∞} (hf : Measurable f) :
    let lengths := List.replicate (2 * length - 1) d
    let hCount : lengths.length + 1 = 2 * length := by simp [lengths]; omega
    wholePeriodSegmentJointMass L d hLength e f =
      lintegral_openArmPinnedChain ⟨1, L⟩ d lengths e
        (fun p ↦ f (fun n ↦ openArmChainPiece ⟨1, L⟩ lengths.length p (n.cast hCount.symm))) := by
  intro lengths hCount
  let B : Box := ⟨1, L⟩
  have hLen : lengths.length = 2 * length - 1 := by simp [lengths]
  let J := MeasurableEquiv.piCongrLeft (fun _ : Fin (2 * length - 1) ↦ Configuration B) (finCongr hLen)
  let R := MeasurableEquiv.piCongrLeft (fun _ : Fin (2 * length) ↦ ConfigurationPath 1 L) (finCongr hCount)
  let g (q : (Fin lengths.length → Configuration B) × (Fin (lengths.length + 1) → ConfigurationPath 1 L)) := f (R q.2)
  have hg : Measurable g := hf.comp (R.measurable.comp measurable_snd)
  have hFlat := lintegral_openArmCutPinnedMeasure_fin B d lengths e hg
  have hF : Measurable (fun p : OpenArmChainSample B lengths.length ↦
      g (openArmJointCoordinates B lengths.length (openArmChainFlatten B lengths.length p).1,
        openArmPieceCoordinates B lengths.length (openArmChainFlatten B lengths.length p).2)) :=
    hg.comp (((openArmJointCoordinates B lengths.length).measurable.prodMap
      (openArmPieceCoordinates B lengths.length).measurable).comp (measurable_openArmChainFlatten B lengths.length))
  rw [lintegral_openArmCutPinnedMeasure B d lengths e hF] at hFlat
  have hPin (y : Fin lengths.length → Configuration B) (i : Fin (lengths.length + 1)) :
      openArmFlatPieceMeasureAt B d lengths e ((openArmJointCoordinates B lengths.length).symm y) i =
        wholePeriodElementaryPinnedMeasure B d (chainPieceEndpoints L hLength e (J y) (i.cast hCount)) := by
    rw [openArmFlatPieceMeasureAt_eq_vertices, MeasurableEquiv.apply_symm_apply,
      show openArmPieceDuration d lengths i = d from openArmPieceDuration_replicate d _ i]
    apply congrArg (wholePeriodElementaryPinnedMeasure B d)
    apply Prod.ext
    · exact (openArmFlatVertex_reindex B e hLen y i.castSucc).symm
    · exact (openArmFlatVertex_reindex B e hLen y i.succ).symm
  have hChange (y : Fin lengths.length → Configuration B) :
      (∫⁻ a, g (y, a) ∂Measure.pi (openArmFlatPieceMeasureAt B d lengths e
          ((openArmJointCoordinates B lengths.length).symm y))) =
        ∫⁻ a, f a ∂chainPieceKernel L d hLength (e, J y) := by
    let m (n : Fin (2 * length)) := wholePeriodElementaryPinnedMeasure B d
      (chainPieceEndpoints L hLength e (J y) n)
    have (n : Fin (2 * length)) : IsFiniteMeasure (m n) := wholePeriodElementaryPinnedMeasure_isFinite B d _
    let hR := measurePreserving_piCongrLeft m (finCongr hCount)
    rw [show openArmFlatPieceMeasureAt B d lengths e ((openArmJointCoordinates B lengths.length).symm y) =
      fun i ↦ m (i.cast hCount) from funext (hPin y), chainPieceKernel_apply]
    exact hR.lintegral_comp hf
  have hJ := measurePreserving_piCongrLeft (fun _ : Fin (2 * length - 1) ↦ (volume : Measure (Configuration B)))
    (finCongr hLen)
  let H (y : Fin (2 * length - 1) → Configuration B) := ∫⁻ a, f a ∂chainPieceKernel L d hLength (e, y)
  have hH : Measurable H := ((hf.lintegral_kernel (κ := chainPieceKernel L d hLength)).comp measurable_prodMk_left)
  calc
    _ = ∫⁻ y : Fin lengths.length → Configuration B, H (J y)
        ∂Measure.pi (fun _ ↦ (volume : Measure (Configuration B))) := (hJ.lintegral_comp hH).symm
    _ = _ := by
      refine (lintegral_congr fun y ↦ (hChange y).symm).trans (hFlat.symm.trans ?_)
      congr 1
      funext p
      apply congrArg f
      funext n
      exact openArmPieceCoordinates_read B lengths.length p (n.cast hCount.symm)

/-- The exact whole-period segment mass obtained from deleting its
legs is the localized weighted bridge kernel used for the diameter bound. -/
theorem wholePeriodSegmentJointMass_eq_markPinnedChainMass (L : SideLength) (T : Temperature)
    (k : ℕ) {A : Set (Torus L)} (hA : MeasurableSet A) (R : ℝ) (α : Set.Icc (0 : ℝ) 1)
    (e : LabelledEndpoints ⟨1, L⟩) :
    let d : {t : ℝ // 0 < t} := ⟨T.val⁻¹ / 2, div_pos (inv_pos.mpr T.property) (by norm_num)⟩
    wholePeriodSegmentJointMass L d (length := halfPieces k) (by unfold halfPieces; omega) e
      (wholePeriodMarkPieceWeight L k A R α) = wholePeriodMarkPinnedChainMass L T k A R α e :=
  wholePeriodSegmentJointMass_eq_pinnedChain L _ _ e (measurable_wholePeriodMarkPieceWeight L k hA R α)

private theorem measurable_wholePeriodBathEndpointKernel (b : Box) (v : Interaction) (t : ℝ) :
    Measurable (Function.uncurry (wholePeriodBathEndpointKernel b v t)) := by
  let K := bridgeEndpointKernel b t (interactionPathWeight b v t)
  have hK : Measurable K := measurable_bridgeEndpointKernel b t (measurable_interactionPathWeight b v t)
  let W (p : LabelledEndpoints b × Configuration b) := K (p.2, p.1.1) * K (p.2, p.1.2)
  have hW : Measurable W := (hK.comp (measurable_snd.prodMk measurable_fst.fst)).mul
    (hK.comp (measurable_snd.prodMk measurable_fst.snd))
  exact hW.lintegral_prod_right'

set_option maxHeartbeats 1800000 in
/-- For each fixed closing permutation and admissible centered mark
collection, remove the selected segments and integrate all their strict
internal joints. The result retains the actual interacting bath kernel
and one marked bridge kernel for each selected segment. -/
theorem lintegral_fixedPermutationLoopMeasure_centeredMarkWeights_le_segmentKernels (b : Box)
    (v : Interaction) (T : Temperature) (σ : Equiv.Perm (Fin b.particles)) (k : ℕ)
    (S : Finset (Fin b.particles))
    (hCuts : Function.Injective (fun q : S × Fin (2 * halfPieces k + 1) ↦
      wholeCut σ k q.1.val q.2.val)) {A : Set (Torus b.side)} (hA : MeasurableSet A)
    (R : ℝ) (α : Set.Icc (0 : ℝ) 1) :
    let d := T.val⁻¹ / 2
    let C := wholePeriodCenteredCollection σ k S hCuts
    let B := b.withParticles (b.particles - C.starts.card * halfPieces k)
    (∫⁻ p, ∏ x : S, wholePeriodMarkPieceWeight b.side k A R α (canonicalWholePeriodMarkPieces b T k x.val (σ, p))
      ∂fixedPermutationLoopMeasure b v d σ) ≤
      ∫⁻ x : C.ExposedArray b.side,
        wholePeriodBathEndpointKernel B v d (C.bathEndpoints x).1 (C.bathEndpoints x).2 *
          ∏ s : C.starts, wholePeriodMarkPinnedChainMass b.side T k A R α (C.segmentEndpoints x s)
        ∂Measure.pi (fun _ ↦ (volume : Measure (Torus b.side))) := by
  intro d C B
  let d' : {t : ℝ // 0 < t} := ⟨d, div_pos (inv_pos.mpr T.property) (by norm_num)⟩
  let bath := Function.uncurry (wholePeriodBathEndpointKernel B v d)
  let f := wholePeriodMarkPieceWeight b.side k A R α
  have hBath : Measurable bath := measurable_wholePeriodBathEndpointKernel B v d
  have hf : Measurable f := measurable_wholePeriodMarkPieceWeight b.side k hA R α
  have hDelete := lintegral_fixedPermutationLoopMeasure_centeredMarkWeights_le b v T σ k S hCuts hA R α
  have hGroup := lintegral_wholePeriodRemovedEndpointWeight_eq_segmentJointMasses b d' C hBath
    (f := fun _ ↦ f) (fun _ ↦ hf)
  refine hDelete.trans_eq ((_root_.Eq.trans ?_ hGroup).trans ?_)
  let E := Finset.equivMap (wholePeriodCenteredStart σ k).toEmbedding S
  · apply lintegral_congr
    intro y
    dsimp only
    congr 1
    apply lintegral_congr
    intro z
    congr 1
    funext w
    let D := b.withParticles (C.starts.card * halfPieces k)
    let paths := wholePeriodChronologicalPaths D ((openArmSingletonPathEquiv D) w.1,
      (openArmSingletonPathEquiv D) w.2)
    exact E.prod_comp (fun s : C.starts ↦ f (fun n ↦ paths (C.segmentHalfSlots (s, n))))
  · apply lintegral_congr
    intro x
    congr 1
    apply Finset.prod_congr rfl
    intro s _
    exact wholePeriodSegmentJointMass_eq_markPinnedChainMass b.side T k hA R α (C.segmentEndpoints x s)

end
end BoseEinstein.MarkedSegment
