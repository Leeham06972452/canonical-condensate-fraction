import BoseEinstein.OpenArmCanonicalSubperiodClosedNormalizationAE
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym

/-! # Coupling the original paths to a finite positive arm selection -/

namespace BoseEinstein

open MeasureTheory Set OpenArmFreezeContext
open scoped ENNReal

open private canonicalSubperiodLiftedBranchMeasure_isFinite from BoseEinstein.OpenArmCanonicalSubperiodFreezeLoss

noncomputable section

/-- Lift a finite measure split of a readout to the original sample.
Both marginals are exact, with the mark drawn only from the readout. -/
theorem exists_finiteReadoutCoupling {Ω Y K : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Y] [MeasurableSpace K] [Fintype K]
    (μ : Measure Ω) [IsFiniteMeasure μ] {read : Ω → Y} (hRead : Measurable read)
    (component : K → Measure Y) (hMass : ∑ s, component s = μ.map read) :
    ∃ P : Measure (Ω × K), MeasurePreserving Prod.fst P μ ∧
      MeasurePreserving (Prod.map read id) P
        (∑ s, (component s).map (fun y ↦ (y, s))) := by
  classical
  let ρ := μ.map read
  have hLaw : MeasurePreserving read μ ρ := ⟨hRead, rfl⟩
  have hLe (s : K) : component s ≤ ρ := by
    apply Measure.le_iff.mpr
    intro A _
    change component s A ≤ (μ.map read) A
    rw [← hMass, Measure.finsetSum_apply]
    exact Finset.single_le_sum (f := fun s : K ↦ component s A) (fun _ _ ↦ zero_le) (Finset.mem_univ s)
  let w (s : K) := (component s).rnDeriv ρ
  have hW (s : K) : Measurable (w s) := Measure.measurable_rnDeriv _ _
  have hDensity (s : K) : ρ.withDensity (w s) = component s := by
    have : IsFiniteMeasure (component s) := isFiniteMeasure_of_le ρ (hLe s)
    exact Measure.withDensity_rnDeriv_eq (component s) ρ (Measure.absolutelyContinuous_of_le (hLe s))
  have hNormalize : (fun y ↦ ∑ s, w s y) =ᵐ[ρ] (1 : Y → ℝ≥0∞) := by
    apply (withDensity_eq_iff_of_sigmaFinite
      (Finset.measurable_fun_sum _ (fun s _ ↦ hW s)).aemeasurable measurable_one.aemeasurable).mp
    rw [withDensity_one]
    rw [show (fun y ↦ ∑ s, w s y) = ∑' s, w s from by
      funext y
      simp only [tsum_fintype, Finset.sum_apply]]
    rw [withDensity_tsum hW, Measure.sum_fintype]
    simp_rw [hDensity]
    exact hMass
  let P := ∑ s, (μ.withDensity (w s ∘ read)).map (fun ω ↦ (ω, s))
  have hInject (s : K) : Measurable (fun ω : Ω ↦ (ω, s)) := measurable_id.prodMk measurable_const
  refine ⟨P, ⟨measurable_fst, ?_⟩, (⟨hRead.prodMap measurable_id, ?_⟩)⟩
  · have hForget (s : K) :
        ((μ.withDensity (w s ∘ read)).map (fun ω ↦ (ω, s))).map Prod.fst = μ.withDensity (w s ∘ read) := by
      rw [Measure.map_map measurable_fst (hInject s)]
      exact Measure.map_id
    unfold P
    rw [Measure.map_finset_sum' measurable_fst.aemeasurable]
    simp_rw [hForget]
    rw [← Measure.sum_fintype, ← withDensity_tsum (fun s ↦ (hW s).comp hRead)]
    rw [withDensity_congr_ae (g := (1 : Ω → ℝ≥0∞)) ?_, withDensity_one]
    filter_upwards [hLaw.quasiMeasurePreserving.ae hNormalize] with ω hω
    rw [tsum_fintype, Finset.sum_apply]
    exact hω
  · have hM : Measurable (Prod.map read (id : K → K)) := hRead.prodMap measurable_id
    have hMap (s : K) :
        ((μ.withDensity (w s ∘ read)).map (fun ω ↦ (ω, s))).map (Prod.map read id) =
          (component s).map (fun y ↦ (y, s)) := by
      rw [Measure.map_map hM (hInject s)]
      have hIn : Measurable (fun y : Y ↦ (y, s)) := measurable_id.prodMk measurable_const
      rw [show Prod.map read id ∘ (fun ω ↦ (ω, s)) = (fun y ↦ (y, s)) ∘ read from rfl,
        ← Measure.map_map hIn hRead,
        map_withDensity_comp_of_preserving hLaw (hW s), hDensity s]
    unfold P
    rw [Measure.map_finset_sum' hM.aemeasurable]
    simp_rw [hMap]

/-- Extend full paths to the positive selection, using the actual
augmented endpoint marginal and the original full-path marginal. -/
theorem OpenArmEndpointModel.exists_pathSelectionCoupling
    {Ω Z I X V E : Type*} [MeasurableSpace Ω] [MeasurableSpace Z] [MeasurableSpace X]
    [Fintype V] [DecidableEq V] {A : V → Type*} [∀ v, MeasurableSpace (A v)]
    (m : Z → OpenArmEndpointModel I X V E A) (ν : Measure (Z × (I → X))) (q : ℝ)
    (base : Z × (I → X) → ℝ≥0∞) (μ : Measure Ω) [IsFiniteMeasure μ]
    {read : Ω → Z × (I → X)} (hRead : Measurable read)
    (hMarginal : (OpenArmEndpointModel.augmentedExteriorMeasure m ν q base).map
      (fun p ↦ (p.1, p.2.2)) = μ.map read) :
    ∃ P : Measure (Ω × (V → Bool)), MeasurePreserving Prod.fst P μ ∧
      MeasurePreserving (fun p ↦ ((read p.1).1, p.2, (read p.1).2)) P
        (OpenArmEndpointModel.augmentedExteriorMeasure m ν q base) := by
  let C (s : V → Bool) := ν.withDensity (fun p ↦ base p * ENNReal.ofReal ((m p.1).selectionWeight q s p.2))
  let forget (p : Z × ((V → Bool) × (I → X))) := (p.1, p.2.2)
  let tag (s : V → Bool) (p : Z × (I → X)) := (p.1, s, p.2)
  have hForget : Measurable forget := measurable_fst.prodMk measurable_snd.snd
  have hTag (s : V → Bool) : Measurable (tag s) :=
    measurable_fst.prodMk (measurable_const.prodMk measurable_snd)
  have hComponent (s : V → Bool) : ((C s).map (tag s)).map forget = C s := by
    rw [Measure.map_map hForget (hTag s)]
    exact Measure.map_id
  have hMass : ∑ s, C s = μ.map read := by
    change (∑ s, (C s).map (tag s)).map forget = μ.map read at hMarginal
    rw [Measure.map_finset_sum' hForget.aemeasurable] at hMarginal
    simpa only [hComponent] using hMarginal
  obtain ⟨P, hFst, hLift⟩ := exists_finiteReadoutCoupling μ hRead C hMass
  let encode (p : (Z × (I → X)) × (V → Bool)) : Z × ((V → Bool) × (I → X)) :=
    (p.1.1, p.2, p.1.2)
  have hEncode : Measurable encode :=
    measurable_fst.fst.prodMk (measurable_snd.prodMk measurable_fst.snd)
  refine ⟨P, hFst, (⟨hEncode.comp hLift.measurable, ?_⟩)⟩
  change P.map (encode ∘ Prod.map read id) = _
  rw [← Measure.map_map hEncode hLift.measurable, hLift.map_eq,
    Measure.map_finset_sum' hEncode.aemeasurable]
  unfold OpenArmEndpointModel.augmentedExteriorMeasure
  apply Finset.sum_congr rfl
  intro s _
  have hIn : Measurable (fun y : Z × (I → X) ↦ (y, s)) := measurable_id.prodMk measurable_const
  rw [Measure.map_map hEncode hIn]
  rfl

set_option maxHeartbeats 1100000 in
/-- At each actual subperiod freezing branch the original lifted paths and
the positive exterior selection are exact marginals of a common measure. -/
theorem exists_canonicalSubperiodPathSelectionCoupling (b : Box) (v : Interaction) (l : ℝ) {t : ℝ}
    (hl : 0 < l) (ht : 0 < t) (τ σ : Equiv.Perm (Fin b.particles)) (F : Finset (Fin b.particles))
    (radius regularity clearance : ℝ) (anchorCap visitorCap : ℕ)
    (baseline : OpenArmPhysicalFreezeRecord (Fin b.particles) (Fin b.particles × Fin 2) b.side)
    (fill : CanonicalSubperiodLift b) (hRad : 0 ≤ radius) (hRange : confinementRange v ≤ radius)
    {ε q : ℝ} (hε : 0 < ε) (hq : 0 < q) (hq₁ : q ≤ 1 / 2)
    (hScale : ε ≤ q ^ (4 * (anchorCap + 1))) (hqSmall : 2 * (2 : ℝ) ^ (2 * anchorCap) * q ≤ 1 / 3)
    (hMean : ∀ᵐ p ∂(canonicalSubperiodFrozenMarkPrior b l ht τ σ F).prod volume,
      CanonicalSubperiodClosedDeficitAt b v l ht τ σ F radius regularity clearance
        anchorCap visitorCap baseline fill ε p) :
    let D := canonicalSubperiodFreezeData b t radius regularity clearance anchorCap visitorCap
    let μ := (canonicalSubperiodLiftedBranchMeasure b v l ht τ σ).restrict
      {p | (D.dynamicGeometry baseline).terminalSet Finset.univ D.markPosition p = F}
    let read := splitCanonicalSubperiodFrozenMarks b F ∘ Prod.fst ∘ exposeFrozenArmArray F
    let model := canonicalSubperiodCutoffEndpointModel b v ht τ σ F radius regularity clearance
      anchorCap visitorCap baseline fill
    let base := canonicalSubperiodPhysicalEndpointBase b v l ht τ σ Finset.univ F radius regularity clearance
      anchorCap visitorCap baseline fill
    let ν := (canonicalSubperiodFrozenMarkPrior b l ht τ σ F).prod volume
    ∃ P : Measure (CanonicalSubperiodArmArray b × (RemainingArm F → Bool)),
      MeasurePreserving Prod.fst P μ ∧
      MeasurePreserving (fun p ↦ ((read p.1).1, p.2, (read p.1).2)) P
        (OpenArmEndpointModel.augmentedExteriorMeasure model ν q base) := by
  intro D μ read model base ν
  have hRead : Measurable read := (splitCanonicalSubperiodFrozenMarks b F).measurable.comp
    (measurable_fst.comp (exposeFrozenArmArray F).measurable)
  let _ := canonicalSubperiodLiftedBranchMeasure_isFinite b v hl ht τ σ
  have : IsFiniteMeasure μ := by
    dsimp only [μ]
    infer_instance
  exact OpenArmEndpointModel.exists_pathSelectionCoupling model ν q base μ hRead
    (map_forget_canonicalSubperiodCutoffPositiveRecord_ae b v l ht τ σ F radius regularity clearance
      anchorCap visitorCap baseline fill hl hRad hRange hε hq hq₁ hScale hqSmall hMean)

end
end BoseEinstein
