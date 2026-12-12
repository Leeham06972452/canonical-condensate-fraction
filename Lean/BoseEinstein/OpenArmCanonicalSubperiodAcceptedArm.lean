import BoseEinstein.OpenArmCanonicalSubperiodEndpointFactors

/-! # Individually accepted arms with a random frozen exterior -/

namespace BoseEinstein

open MeasureTheory ProbabilityTheory Set OpenArmFreezeContext
open OAI.HardSphere
open scoped ENNReal

noncomputable section

private def weightedArmMass {Z A : Type*} [MeasurableSpace Z] [MeasurableSpace A]
    (K : Kernel Z A) (w : Z × A → ℝ≥0∞) (z : Z) : ℝ≥0∞ :=
  ∫⁻ a, w (z, a) ∂K z

private theorem weightedArmMass_le_one {Z A : Type*} [MeasurableSpace Z] [MeasurableSpace A]
    (K : Kernel Z A) [IsMarkovKernel K] (w : Z × A → ℝ≥0∞) (hw₁ : ∀ p, w p ≤ 1) (z : Z) :
    weightedArmMass K w z ≤ 1 :=
  (lintegral_mono (fun a ↦ hw₁ (z, a))).trans_eq (by simp)

private def normalizeWeightedArm {Z A : Type*} [MeasurableSpace Z] [MeasurableSpace A]
    (K : Kernel Z A) [IsMarkovKernel K] {w : Z × A → ℝ≥0∞} (hw : Measurable w) : Kernel Z A :=
  Kernel.piecewise ((measurableSet_eq_fun (hw.lintegral_kernel_prod_right' (κ := K))
    (measurable_const (a := (0 : ℝ≥0∞)))).compl)
    (K.withDensity fun z a ↦ (weightedArmMass K w z)⁻¹ * w (z, a)) K

private theorem normalizeWeightedArm_eq_smul {Z A : Type*} [MeasurableSpace Z] [MeasurableSpace A]
    (K : Kernel Z A) [IsMarkovKernel K] {w : Z × A → ℝ≥0∞} (hw : Measurable w)
    (z : Z) (hz : weightedArmMass K w z ≠ 0) :
    normalizeWeightedArm K hw z = (weightedArmMass K w z)⁻¹ • (K z).withDensity (fun a ↦ w (z, a)) := by
  let g (y : Z) (a : A) := (weightedArmMass K w y)⁻¹ * w (y, a)
  have hM : Measurable (weightedArmMass K w) := hw.lintegral_kernel_prod_right'
  have hg : Measurable (Function.uncurry g) := (hM.inv.comp measurable_fst).mul hw
  have hWz : Measurable (fun a ↦ w (z, a)) := hw.comp measurable_prodMk_left
  have hz' : z ∈ {y | (∫⁻ a, w (y, a) ∂K y) = 0}ᶜ := hz
  unfold normalizeWeightedArm
  rw [Kernel.piecewise_apply, ite_eq_left hz', Kernel.withDensity_apply K (f := g) hg z]
  exact withDensity_smul _ hWz

private theorem normalizeWeightedArm_smul {Z A : Type*} [MeasurableSpace Z] [MeasurableSpace A]
    (K : Kernel Z A) [IsMarkovKernel K] {w : Z × A → ℝ≥0∞} (hw : Measurable w)
    (hw₁ : ∀ p, w p ≤ 1) (z : Z) :
    weightedArmMass K w z • normalizeWeightedArm K hw z = (K z).withDensity (fun a ↦ w (z, a)) := by
  by_cases hz : weightedArmMass K w z = 0
  · rw [hz, zero_smul]
    symm
    apply Measure.measure_univ_eq_zero.mp
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    exact hz
  · rw [normalizeWeightedArm_eq_smul K hw z hz, smul_smul,
      ENNReal.mul_inv_cancel hz (ne_top_of_le_ne_top ENNReal.one_ne_top (weightedArmMass_le_one K w hw₁ z)),
      one_smul]

private theorem normalizeWeightedArm_isMarkov {Z A : Type*} [MeasurableSpace Z] [MeasurableSpace A]
    (K : Kernel Z A) [IsMarkovKernel K] {w : Z × A → ℝ≥0∞} (hw : Measurable w)
    (hw₁ : ∀ p, w p ≤ 1) : IsMarkovKernel (normalizeWeightedArm K hw) := by
  constructor
  intro z
  by_cases hz : weightedArmMass K w z = 0
  · unfold normalizeWeightedArm
    have hz' : ¬ z ∈ {y | (∫⁻ a, w (y, a) ∂K y) = 0}ᶜ := not_not_intro hz
    rw [Kernel.piecewise_apply, ite_eq_right hz']
    infer_instance
  · constructor
    rw [normalizeWeightedArm_eq_smul K hw z hz, Measure.smul_apply, smul_eq_mul,
      withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, ← weightedArmMass,
      ENNReal.inv_mul_cancel hz (ne_top_of_le_ne_top ENNReal.one_ne_top (weightedArmMass_le_one K w hw₁ z))]

variable (b : Box) (v : Interaction) {r : ℝ} (hr : 0 < r)
  (τ σ : Equiv.Perm (Fin b.particles)) (S F : Finset (Fin b.particles))
  (radius regularity clearance : ℝ) (anchorCap visitorCap : ℕ)
  (baseline : OpenArmPhysicalFreezeRecord (Fin b.particles) (Fin b.particles × Fin 2) b.side)
  (fill : CanonicalSubperiodLift b)

/-- Reinsert a proposed mark using the measured exterior; the arbitrary
values assigned to the other unfrozen marks are ignored by this arm. -/
def canonicalSubperiodArmRecord (F : Finset (Fin b.particles))
    (p : SubperiodFrozenMarkExterior b F × Torus b.side) :
    SubperiodOuterRecord b × (FrozenArm F → CanonicalSubperiodLift b) :=
  let x := (splitConfinedGroups (fun _ ↦ Torus b.side) F).symm ((fun _ ↦ p.2), p.1.1.2)
  (((p.1.1.1.1, x), p.1.1.1.2), p.1.2)

theorem measurable_canonicalSubperiodArmRecord (F : Finset (Fin b.particles)) :
    Measurable (canonicalSubperiodArmRecord b F) := by
  let x (p : SubperiodFrozenMarkExterior b F × Torus b.side) :=
    (splitConfinedGroups (fun _ ↦ Torus b.side) F).symm ((fun _ ↦ p.2), p.1.1.2)
  have hx : Measurable x := (splitConfinedGroups (fun _ ↦ Torus b.side) F).symm.measurable.comp
    ((Measurable.of_eval fun _ ↦ measurable_snd).prodMk measurable_fst.fst.snd)
  exact ((measurable_fst.fst.fst.fst.prodMk hx).prodMk measurable_fst.fst.fst.snd).prodMk measurable_fst.snd

/-- The remaining arm's lifted reference, indexed by the real random
record and its own mark position. -/
def canonicalSubperiodRecordedArmKernel (j : RemainingArm F) :
    Kernel (SubperiodFrozenMarkExterior b F × Torus b.side) (CanonicalSubperiodLift b) :=
  (canonicalSubperiodLiftKernel b hr τ σ j.val).comap
    (fun p ↦ (canonicalSubperiodArmRecord b F p).1)
    ((measurable_canonicalSubperiodArmRecord b F).fst)

instance (j : RemainingArm F) : IsMarkovKernel (canonicalSubperiodRecordedArmKernel b hr τ σ F j) := by
  unfold canonicalSubperiodRecordedArmKernel
  infer_instance

set_option maxHeartbeats 1200000 in
private def canonicalSubperiodRecordedArmWeightBundle (j : RemainingArm F) :
    {w : (SubperiodFrozenMarkExterior b F × Torus b.side) × CanonicalSubperiodLift b → ℝ≥0∞ // Measurable w} := by
  let Q := (SubperiodFrozenMarkExterior b F × Torus b.side) × CanonicalSubperiodLift b
  let D := canonicalSubperiodFreezeData b r radius regularity clearance anchorCap visitorCap
  let G := D.dynamicGeometry baseline
  let z (p : Q) := canonicalSubperiodArmRecord b F p.1
  let t (p : Q) := (z p, p.2)
  have hz : Measurable z := (measurable_canonicalSubperiodArmRecord b F).comp measurable_fst
  have ht : Measurable t := hz.prodMk measurable_snd
  let E : Set Q := {p | p.2 ∈ G.allowedArms S F D.markPosition fill (z p) j}
  have hE : MeasurableSet E := ht (G.measurableSet_recordedSectionArmAllowed S F D.markPosition
    D.measurable_markPositions fill j)
  let insert (p : Q) : (FrozenArm F → CanonicalSubperiodLift b) ×
      (RemainingArm F → CanonicalSubperiodLift b) := (p.1.1.2, fun _ ↦ p.2)
  have hInsert : Measurable insert :=
    measurable_fst.fst.snd.prodMk (Measurable.of_eval fun _ ↦ measurable_snd)
  let W (d : Fin 2) (p : Q) :=
    canonicalSubperiodLiftedFactor b v r τ σ F d (.inr (.inl j)) (insert p).1 (insert p).2
  have hM (d : Fin 2) : Measurable (W d) :=
    (measurable_canonicalSubperiodLiftedFactor b v r τ σ F d (.inr (.inl j))).comp hInsert
  exact ⟨E.indicator (W 0 * W 1), ((hM 0).mul (hM 1)).indicator hE⟩

/-- The actual allowed-path test times both individual interaction factors. -/
def canonicalSubperiodRecordedArmWeight (j : RemainingArm F) :
    (SubperiodFrozenMarkExterior b F × Torus b.side) × CanonicalSubperiodLift b → ℝ≥0∞ :=
  (canonicalSubperiodRecordedArmWeightBundle b v (r := r) τ σ S F radius regularity clearance
    anchorCap visitorCap baseline fill j).val

theorem measurable_canonicalSubperiodRecordedArmWeight (j : RemainingArm F) :
    Measurable (canonicalSubperiodRecordedArmWeight b v (r := r) τ σ S F radius regularity clearance
      anchorCap visitorCap baseline fill j) :=
  (canonicalSubperiodRecordedArmWeightBundle b v (r := r) τ σ S F radius regularity clearance
    anchorCap visitorCap baseline fill j).property

theorem canonicalSubperiodRecordedArmWeight_le_one (j : RemainingArm F)
    (p : (SubperiodFrozenMarkExterior b F × Torus b.side) × CanonicalSubperiodLift b) :
    canonicalSubperiodRecordedArmWeight b v (r := r) τ σ S F radius regularity clearance
      anchorCap visitorCap baseline fill j p ≤ 1 := by
  let z := canonicalSubperiodArmRecord b F p.1
  let read (_ : Fin b.particles × Fin 2) (_ : Unit) (a : CanonicalSubperiodLift b) :=
    openArmPinnedSamplePath b.side r a.2
  have hBound (d : Fin 2) :
      canonicalSubperiodLiftedFactor b v r τ σ F d (.inr (.inl j)) z.2 (fun _ ↦ p.2) ≤ 1 :=
    (subperiodArmPieces F d (subperiodCanonicalAssignment τ σ d) read
      (fun _ ↦ (measurable_openArmPinnedSamplePath b.side r).comp measurable_snd.snd)).factor_le_one
        subperiodArmInterval v r (.inr (.inl j)) ((), z.2) (fun _ ↦ p.2)
  unfold canonicalSubperiodRecordedArmWeight canonicalSubperiodRecordedArmWeightBundle
  exact (indicator_le_self' (fun _ _ ↦ bot_le) p).trans (mul_le_one' (hBound 0) (hBound 1))

set_option maxHeartbeats 1000000 in
private def canonicalSubperiodRecordedArmDensityBundle (j : RemainingArm F) :
    {h : SubperiodFrozenMarkExterior b F × Torus b.side → ℝ≥0∞ // Measurable h} := by
  let a (p : SubperiodFrozenMarkExterior b F × Torus b.side) :=
    ((subperiodHalfAt p.1.1.1.2 j.val.2).1 ((subperiodCanonicalAssignment τ σ j.val.2).symm j.val.1))
  have hExterior : Measurable (fun p : SubperiodFrozenMarkExterior b F × Torus b.side ↦
      p.1.1.1.2) := measurable_fst.fst.fst.snd
  have ha : Measurable a := (measurable_pi_apply _).comp
    ((measurable_subperiodHalfAt j.val.2).fst.comp hExterior)
  let heat := freeTorusHeatKernel b.side r
  let pins (p : SubperiodFrozenMarkExterior b F × Torus b.side) := (a p, p.2)
  let K := canonicalSubperiodRecordedArmKernel b hr τ σ F j
  let w := canonicalSubperiodRecordedArmWeight b v (r := r) τ σ S F radius regularity clearance
    anchorCap visitorCap baseline fill j
  have hw : Measurable w := measurable_canonicalSubperiodRecordedArmWeight b v (r := r) τ σ S F radius
    regularity clearance anchorCap visitorCap baseline fill j
  have hHeat : Measurable (Function.uncurry heat ∘ pins) :=
    (measurable_freeTorusHeatKernel b.side r).comp (ha.prodMk measurable_snd)
  have hMass : Measurable (weightedArmMass K w) := hw.lintegral_kernel_prod_right'
  exact ⟨(Function.uncurry heat ∘ pins) * weightedArmMass K w, hHeat.mul hMass⟩

/-- Endpoint factor before mutual surviving-arm interactions. -/
def canonicalSubperiodRecordedArmDensity (j : RemainingArm F) :
    SubperiodFrozenMarkExterior b F × Torus b.side → ℝ≥0∞ :=
  (canonicalSubperiodRecordedArmDensityBundle b v hr τ σ S F radius regularity clearance
    anchorCap visitorCap baseline fill j).val

theorem measurable_canonicalSubperiodRecordedArmDensity (j : RemainingArm F) :
    Measurable (canonicalSubperiodRecordedArmDensity b v hr τ σ S F radius regularity clearance
      anchorCap visitorCap baseline fill j) :=
  (canonicalSubperiodRecordedArmDensityBundle b v hr τ σ S F radius regularity clearance
    anchorCap visitorCap baseline fill j).property

theorem canonicalSubperiodRecordedArmDensity_ne_top (j : RemainingArm F)
    (p : SubperiodFrozenMarkExterior b F × Torus b.side) :
    canonicalSubperiodRecordedArmDensity b v hr τ σ S F radius regularity clearance
      anchorCap visitorCap baseline fill j p ≠ ∞ := by
  unfold canonicalSubperiodRecordedArmDensity canonicalSubperiodRecordedArmDensityBundle
  apply ENNReal.mul_ne_top (freeTorusHeatKernel_ne_top b.side hr _ _)
  exact ne_top_of_le_ne_top ENNReal.one_ne_top
    (weightedArmMass_le_one _ _ (canonicalSubperiodRecordedArmWeight_le_one b v (r := r) τ σ S F
      radius regularity clearance anchorCap visitorCap baseline fill j) p)

/-- The normalized individually accepted lifted law, with a measurable
reference fallback at zero weight. -/
def canonicalSubperiodAcceptedArmKernel (j : RemainingArm F) :
    Kernel (SubperiodFrozenMarkExterior b F × Torus b.side) (CanonicalSubperiodLift b) :=
  normalizeWeightedArm (canonicalSubperiodRecordedArmKernel b hr τ σ F j)
    (measurable_canonicalSubperiodRecordedArmWeight b v (r := r) τ σ S F radius regularity clearance
      anchorCap visitorCap baseline fill j)

instance (j : RemainingArm F) : IsMarkovKernel
    (canonicalSubperiodAcceptedArmKernel b v hr τ σ S F radius regularity clearance
      anchorCap visitorCap baseline fill j) :=
  normalizeWeightedArm_isMarkov _ _ (canonicalSubperiodRecordedArmWeight_le_one b v (r := r)
    τ σ S F radius regularity clearance anchorCap visitorCap baseline fill j)

/-- Scaling the normalized kernel by the endpoint factor recovers the
free endpoint heat times the individually weighted pinned lift. -/
theorem canonicalSubperiodRecordedArmDensity_smul (j : RemainingArm F)
    (p : SubperiodFrozenMarkExterior b F × Torus b.side) :
    canonicalSubperiodRecordedArmDensity b v hr τ σ S F radius regularity clearance
      anchorCap visitorCap baseline fill j p •
    canonicalSubperiodAcceptedArmKernel b v hr τ σ S F radius regularity clearance
      anchorCap visitorCap baseline fill j p =
      canonicalSubperiodArmHeat b r τ σ p.1.1.1 j.val p.2 •
        ((canonicalSubperiodRecordedArmKernel b hr τ σ F j) p).withDensity
          (fun a ↦ canonicalSubperiodRecordedArmWeight b v (r := r) τ σ S F radius regularity clearance
            anchorCap visitorCap baseline fill j (p, a)) := by
  let K := canonicalSubperiodRecordedArmKernel b hr τ σ F j
  let w := canonicalSubperiodRecordedArmWeight b v (r := r) τ σ S F radius regularity clearance
    anchorCap visitorCap baseline fill j
  let H := canonicalSubperiodArmHeat b r τ σ p.1.1.1 j.val p.2
  have hw : Measurable w := measurable_canonicalSubperiodRecordedArmWeight b v (r := r) τ σ S F
    radius regularity clearance anchorCap visitorCap baseline fill j
  change (H * weightedArmMass K w p) • normalizeWeightedArm K hw p =
    H • (K p).withDensity (fun a ↦ w (p, a))
  rw [← smul_smul]
  exact congrArg (H • ·)
    (normalizeWeightedArm_smul K hw (canonicalSubperiodRecordedArmWeight_le_one b v (r := r) τ σ S F radius
      regularity clearance anchorCap visitorCap baseline fill j) p)

set_option maxHeartbeats 1500000 in
/-- At the actual terminal record the arm's tested path distribution
depends on the measured record and its own unfrozen mark only. -/
theorem canonicalSubperiodRecordedArmKernel_withDensity_eq_actual (j : RemainingArm F)
    (e : SubperiodFrozenMarkExterior b F) (u : UnfrozenMarkPositions b F) :
    let x := u ⟨j.val.1, j.property⟩
    let z := (splitCanonicalSubperiodFrozenMarks b F).symm (e, u)
    let D := canonicalSubperiodFreezeData b r radius regularity clearance anchorCap visitorCap
    let G := D.dynamicGeometry baseline
    ((canonicalSubperiodRecordedArmKernel b hr τ σ F j) (e, x)).withDensity
      (fun a ↦ canonicalSubperiodRecordedArmWeight b v (r := r) τ σ S F radius regularity clearance
        anchorCap visitorCap baseline fill j ((e, x), a)) =
    (canonicalSubperiodLiftKernel b hr τ σ j.val z.1).withDensity
      ((G.allowedArms S F D.markPosition fill z j).indicator (fun a ↦
        canonicalSubperiodLiftedFactor b v r τ σ F 0 (.inr (.inl j)) z.2 (fun _ ↦ a) *
          canonicalSubperiodLiftedFactor b v r τ σ F 1 (.inr (.inl j)) z.2 (fun _ ↦ a))) := by
  intro x z D G
  let z' := canonicalSubperiodArmRecord b F (e, x)
  have hF (w : UnfrozenMarkPositions b F) (i : F) :
      ((splitCanonicalSubperiodFrozenMarks b F).symm (e, w)).1.1.2 i.val = e.1.2 i := by
    change (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin b.particles ↦ Torus b.side)
      (fun i ↦ i ∈ F)).symm (e.1.2, w) i.val = _
    simp [MeasurableEquiv.piEquivPiSubtypeProd, Equiv.piEquivPiSubtypeProd_symm_apply, i.property]
  have hU (w : UnfrozenMarkPositions b F) (i : {i : Fin b.particles // i ∉ F}) :
      ((splitCanonicalSubperiodFrozenMarks b F).symm (e, w)).1.1.2 i.val = w i := by
    change (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin b.particles ↦ Torus b.side)
      (fun i ↦ i ∈ F)).symm (e.1.2, w) i.val = _
    simp [MeasurableEquiv.piEquivPiSubtypeProd, Equiv.piEquivPiSubtypeProd_symm_apply, i.property]
  have hPin : z'.1.1.2 j.val.1 = z.1.1.2 j.val.1 :=
    (hU (fun _ ↦ x) ⟨j.val.1, j.property⟩).trans (hU u ⟨j.val.1, j.property⟩).symm
  have hRef : canonicalSubperiodRecordedArmKernel b hr τ σ F j (e, x) =
      canonicalSubperiodLiftKernel b hr τ σ j.val z.1 := by
    rw [canonicalSubperiodRecordedArmKernel, Kernel.comap_apply]
    change canonicalSubperiodLiftKernel b hr τ σ j.val z'.1 = canonicalSubperiodLiftKernel b hr τ σ j.val z.1
    simp only [canonicalSubperiodLiftKernel, Kernel.comap_apply, subperiodOuterArmEndpoint_canonical]
    congr 2
  have hMarks (i : Fin b.particles) (hi : i ∈ F) (d : Fin 2) :
      D.markPosition z'.1 i d = D.markPosition z.1 i d := by
    change z'.1.1.2 i = z.1.1.2 i
    exact (hF (fun _ ↦ x) ⟨i, hi⟩).trans (hF u ⟨i, hi⟩).symm
  have hAllowed : G.allowedArms S F D.markPosition fill z' j = G.allowedArms S F D.markPosition fill z j :=
    D.allowedArms_congr_other_marks baseline S F fill (ω := z'.1) (ω' := z.1) (fun _ ↦ rfl)
      hMarks e.2 j hPin
  rw [hRef]
  congr 1
  funext a
  let W (a : CanonicalSubperiodLift b) :=
    canonicalSubperiodLiftedFactor b v r τ σ F 0 (.inr (.inl j)) z.2 (fun _ ↦ a) *
    canonicalSubperiodLiftedFactor b v r τ σ F 1 (.inr (.inl j)) z.2 (fun _ ↦ a)
  let P : Set ((SubperiodFrozenMarkExterior b F × Torus b.side) × CanonicalSubperiodLift b) :=
    {p | p.2 ∈ G.allowedArms S F D.markPosition fill (canonicalSubperiodArmRecord b F p.1) j}
  change P.indicator (fun p ↦ canonicalSubperiodLiftedFactor b v r τ σ F 0 (.inr (.inl j))
    (canonicalSubperiodArmRecord b F p.1).2 (fun _ ↦ p.2) *
    canonicalSubperiodLiftedFactor b v r τ σ F 1 (.inr (.inl j))
    (canonicalSubperiodArmRecord b F p.1).2 (fun _ ↦ p.2)) ((e, x), a) =
      (G.allowedArms S F D.markPosition fill z j).indicator W a
  by_cases ha : a ∈ G.allowedArms S F D.markPosition fill z j
  · have hp : ((e, x), a) ∈ P := by
      change a ∈ G.allowedArms S F D.markPosition fill z' j
      rwa [hAllowed]
    rw [indicator_of_mem hp, indicator_of_mem ha]
    rfl
  · have hp : ((e, x), a) ∉ P := by
      change a ∉ G.allowedArms S F D.markPosition fill z' j
      rwa [hAllowed]
    rw [indicator_of_notMem hp, indicator_of_notMem ha]

end
end BoseEinstein
