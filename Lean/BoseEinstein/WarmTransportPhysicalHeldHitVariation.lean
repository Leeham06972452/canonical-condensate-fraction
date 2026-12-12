import BoseEinstein.WarmTransportHeldHitVariation
import BoseEinstein.WarmTransportGibbsRouteLocality
import BoseEinstein.WarmTransportOrderedTerminalIntensity
import BoseEinstein.DeletionTransportAveragedProjection

/-! Replacing the physical terminal hit by its unary weight after erasure. -/

namespace BoseEinstein.OpenArmWholePeriodStitch

open Filter MeasureTheory ProbabilityTheory Set
open scoped Classical ENNReal

noncomputable section

set_option quotPrecheck false
set_option maxHeartbeats 1400000

variable {b : Box} {k n : ℕ} (s : OpenArmWholePeriodStitch b k) (t : s.FreeRootTag)
  (all : Fin (n + 1) ↪ s.Active) (hAll : t.root ∉ deletionOrderedRouteSupport all)
  (hFrozen : Disjoint (deletionOrderedRouteSupport all) t.frozen)
  [Fintype s.Exposed] [Fintype s.Exterior] [DiscreteMeasurableSpace s.Arm]
  (v : Interaction) (r reg clearance : ℝ) (cap visitors : ℕ) (fill : s.FreezeArm)

local notation "X" => Torus b.side
local notation "I" => Fin (n + 1)
local notation "Held" => s.WarmTransportOrderedHeld t all hAll
local notation "ρ" => Measure.pi (fun _ : I ↦ (volume : Measure X))
local notation "raw" => s.warmTransportOrderedClosedRouteUnary t all hAll v r reg clearance cap visitors fill hFrozen
local notation "norm" => s.warmTransportOrderedNormalizedUnary t v r reg clearance cap visitors fill all hAll hFrozen
local notation "anchor" => s.warmTransportOrderedIncomingAnchor t all hAll hFrozen
local notation "bad" => fun x y ↦ torusDistance b.side x y ≤ clearance

/-- The exact held Gibbs terminal submeasure and the unary-weighted held
Gibbs law differ after canonical erasure by a cost proportional to the
local exclusion volume and the physical anchor cap. -/
theorem warmTransportHeldGibbsHit_readoutVariation_le
    {Y : Type*} [MeasurableSpace Y] (a : Held) (i : I)
    (K : Kernel ({l : I // l ≠ i} → X) Y) [IsMarkovKernel K]
    {U : Set X} (hU : MeasurableSet U) (hs₀ : 0 ≤ clearance) (hs : clearance ≤ r)
    {M : ℝ} (hM₀ : 0 ≤ M) (hM : ∀ j, ∀ᵐ x ∂(volume : Measure X), norm j (a, x) ≤ M)
    (hPart : 0 < ∫ u, deletionCompleteGibbsWeight bad (raw a) u ∂ρ)
    (hSmall : M * (((2 * cap : ℕ) : ℝ) * (4 * Real.pi * clearance ^ 3)) < 1) :
    let π := (ρ).withDensity (fun u ↦ ENNReal.ofReal (deletionNormalizedDensity ρ
      (deletionCompleteGibbsWeight bad (raw a)) u))
    let φ := @deletionRetainedRemainder I X i
    let A := {u : I → X | u i ∈ U}
    let q := ∫ x in U, norm i (a, x)
    ∃ (hπ : IsProbabilityMeasure π),
      let _ : IsProbabilityMeasure π := hπ
      ((K ∘ₘ ((π.restrict A).map φ)).toSignedMeasure -
        q • (K ∘ₘ π.map φ).toSignedMeasure).totalVariation univ ≤
        ENNReal.ofReal (M * (((2 * cap : ℕ) : ℝ) * (4 * Real.pi * clearance ^ 3))) := by
  intro π φ A q
  let f := fun j x ↦ norm j (a, x)
  let W := deletionCompleteGibbsWeight bad f
  let Edges := deletionTorusAnchorEdges b.side (anchor a) r clearance
  let B := 4 * Real.pi * clearance ^ 3
  obtain ⟨hLaw, hProb, hf, hSupp, hCap, _⟩ :=
    s.warmTransportHeldGibbs_overlapProperties t all hAll hFrozen v r reg clearance cap visitors fill a
      (hs₀.trans hs) hM hPart
  have hEquiv : deletionPositionGibbsWeight Edges f (fun x y ↦ if bad x y then 0 else 1) = W := by
    funext u
    unfold W deletionCompleteGibbsWeight
    convert deletionPositionGibbsWeight_torusAnchorEdges b.side (anchor a) f r clearance hSupp u using 2
    ext e
    simp
  have hBad : MeasurableSet {z : X × X | bad z.1 z.2} :=
    measurableSet_le (continuous_torusDistance b.side).measurable measurable_const
  have hSym (x y : X) : bad x y ↔ bad y x := by
    change torusDistance b.side x y ≤ clearance ↔ torusDistance b.side y x ≤ clearance
    rw [torusDistance_comm b.side x y]
  have hVol (y : X) : (volume : Measure X).real {x | bad x y} ≤ B := by
    simpa only [B, deletionTorusExclusionBall, torusDistance_comm b.side] using
      volume_deletionTorusExclusionBall_le b.side y hs₀
  have hD : (deletionIncidentEdges Edges i).card ≤ 2 * cap :=
    card_deletionIncidentEdges_torusAnchorEdges_le_of_anchorCap b.side (anchor a) (hs₀.trans hs) hs i (hCap i)
  obtain ⟨hW, hWI, hW₀⟩ := deletionCompleteGibbsWeight_properties bad hBad f
    (fun j ↦ hf.measurable j ()) (fun j ↦ hf.integrable j ()) (fun j ↦ hf.nonneg j ())
  have hπ : IsProbabilityMeasure π := by
    dsimp only [π]
    rw [hLaw]
    exact hProb
  refine ⟨hπ, ?_⟩
  have hEq : ∀ (Q : Measure (I → X)) (hQ : IsProbabilityMeasure Q), π = Q →
      let _ : IsProbabilityMeasure Q := hQ
      ((K ∘ₘ ((Q.restrict A).map φ)).toSignedMeasure -
        q • (K ∘ₘ Q.map φ).toSignedMeasure).totalVariation univ ≤ ENNReal.ofReal (M * (((2 * cap : ℕ) : ℝ) * B)) →
      ((K ∘ₘ ((π.restrict A).map φ)).toSignedMeasure -
        q • (K ∘ₘ π.map φ).toSignedMeasure).totalVariation univ ≤ ENNReal.ofReal (M * (((2 * cap : ℕ) : ℝ) * B)) := by
    intro Q _ hQ _ hTV
    subst Q
    exact hTV
  have hTV := deletionGibbsHit_readoutVariation_le volume Edges f bad i hU hBad hSym
    (fun e he ↦ ((mem_deletionTorusAnchorEdges b.side (anchor a) r clearance e).mp he).1)
    (hf.integrable i ()) (Eventually.of_forall (hf.nonneg i ())) (hf.normalized i ())
    hM₀ (hf.upper i ()) (show 0 ≤ B by dsimp [B]; positivity) hVol hD hSmall K
  let Q := (ρ).withDensity (fun u ↦ ENNReal.ofReal (deletionNormalizedDensity ρ
    (deletionPositionGibbsWeight Edges f (fun x y ↦ if bad x y then 0 else 1)) u))
  have hQ : IsProbabilityMeasure Q := by
    dsimp only [Q]
    rw [hEquiv]
    exact hProb
  have hPQ : π = Q := by
    dsimp only [Q]
    rw [hEquiv]
    exact hLaw
  exact hEq Q hQ hPQ (hTV (hEquiv ▸ hW) (hEquiv ▸ hW₀) (hEquiv ▸ hWI) hQ)

/-- A held position mixture with fixed-hinge errors compares to the exact
endpoint-deleted Gibbs hit law. The individual unary masses multiply the
resampling errors, and the hit error uses just the number of home labels. -/
theorem warmTransportHeldGibbsHitMixture_readoutVariation_le
    {Y : Type*} [MeasurableSpace Y] (a : Held) (eligible : Finset I)
    (K : (i : I) → Kernel ({l : I // l ≠ i} → X) Y) [∀ i, IsMarkovKernel (K i)]
    {U : Set X} (hU : MeasurableSet U) (hs₀ : 0 ≤ clearance) (hs : clearance ≤ r)
    {M : ℝ} (hM₀ : 0 ≤ M) (hM : ∀ j, ∀ᵐ x ∂(volume : Measure X), norm j (a, x) ≤ M)
    (hPart : 0 < ∫ u, deletionCompleteGibbsWeight bad (raw a) u ∂ρ)
    (hSmall : M * (((2 * cap : ℕ) : ℝ) * (4 * Real.pi * clearance ^ 3)) < 1)
    (T : I → SignedMeasure Y) (ε : ℝ≥0∞) :
    let π := (ρ).withDensity (fun u ↦ ENNReal.ofReal (deletionNormalizedDensity ρ
      (deletionCompleteGibbsWeight bad (raw a)) u))
    let φ := @deletionRetainedRemainder I X
    let A (i : I) := {u : I → X | u i ∈ U}
    let q (i : I) := ∫ x in U, norm i (a, x)
    let e := M * (((2 * cap : ℕ) : ℝ) * (4 * Real.pi * clearance ^ 3))
    (hπ : IsProbabilityMeasure π) →
    let _ : IsProbabilityMeasure π := hπ
    (∀ i ∈ eligible, 0 < q i →
      ((K i ∘ₘ π.map (φ i)).toSignedMeasure - T i).totalVariation univ ≤ ε) →
    ((∑ i ∈ eligible, (K i ∘ₘ ((π.restrict (A i)).map (φ i))).toSignedMeasure) -
      ∑ i ∈ eligible, q i • T i).totalVariation univ ≤
        ENNReal.ofReal ((eligible.card : ℝ) * e) +
          ENNReal.ofReal (∑ i ∈ eligible, q i) * ε := by
  intro π φ A q e hπ hInst hT
  let H (i : I) := (K i ∘ₘ ((π.restrict (A i)).map (φ i))).toSignedMeasure
  let B (i : I) := (K i ∘ₘ π.map (φ i)).toSignedMeasure
  have hq (i : I) : 0 ≤ q i := integral_nonneg fun z ↦
    s.warmTransportOrderedNormalizedUnary_nonneg t all hAll hFrozen v r reg clearance cap visitors fill i (a, z)
  have he : 0 ≤ e := by
    dsimp only [e]
    positivity
  have hHit (i : I) : (H i - q i • B i).totalVariation univ ≤ ENNReal.ofReal e := by
    obtain ⟨_, hTV⟩ := s.warmTransportHeldGibbsHit_readoutVariation_le t all hAll hFrozen v r reg clearance cap
      visitors fill a i (K i) hU hs₀ hs hM₀ hM hPart hSmall
    exact hTV
  have hExact :
      ((∑ i ∈ eligible, H i) - ∑ i ∈ eligible, q i • B i).totalVariation univ ≤
        ENNReal.ofReal ((eligible.card : ℝ) * e) := by
    have h := deletionMixture_totalVariation_le eligible (fun _ ↦ (1 : ℝ)) H (fun i ↦ q i • B i)
      (fun _ ↦ ENNReal.ofReal e) (fun _ _ ↦ zero_le_one) (fun i _ ↦ hHit i)
    rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
    simpa only [one_smul, ENNReal.ofReal_one, one_mul, Finset.sum_const, nsmul_eq_mul] using h
  let T' (i : I) := if 0 < q i then T i else B i
  have hReweight : (∑ i ∈ eligible, q i • T' i) = ∑ i ∈ eligible, q i • T i := by
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : 0 < q i
    · simp only [T', ite_eq_left hi]
    · simp only [le_antisymm (le_of_not_gt hi) (hq i), zero_smul]
  have hMix := deletionMixture_totalVariation_le eligible q B T' (fun _ ↦ ε) (fun i _ ↦ hq i)
    (fun i hi ↦ by
      by_cases hqi : 0 < q i
      · simpa only [T', ite_eq_left hqi] using hT i hi hqi
      · rw [show T' i = B i from ite_eq_right hqi, sub_self, SignedMeasure.totalVariation_zero]
        simp)
  rw [hReweight, ← Finset.sum_mul, ← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ hq i)] at hMix
  have h := deletionTransport_totalVariation_le (∑ i ∈ eligible, H i) (∑ i ∈ eligible, q i • T i)
    (∑ i ∈ eligible, q i • B i) (∑ i ∈ eligible, q i • T i) hExact
    (show ((∑ i ∈ eligible, q i • T i) - (∑ i ∈ eligible, q i • T i)).totalVariation univ ≤ 0 by
      simp [SignedMeasure.totalVariation_zero]) hMix
  simpa only [add_zero] using h

/-- A family of positive, fixed-hinge likelihoods yields the corresponding
comparison of Gibbs terminal mixtures after erasure and random renaming. -/
theorem warmTransportHeldGibbsHitMixture_likelihoodVariation_le
    {Y : Type*} [MeasurableSpace Y] (a : Held) (eligible : Finset I)
    (K : (i : I) → Kernel ({l : I // l ≠ i} → X) Y) [∀ i, IsMarkovKernel (K i)]
    {U : Set X} (hU : MeasurableSet U) (hs₀ : 0 ≤ clearance) (hs : clearance ≤ r)
    {M : ℝ} (hM₀ : 0 ≤ M) (hM : ∀ j, ∀ᵐ x ∂(volume : Measure X), norm j (a, x) ≤ M)
    (hPart : 0 < ∫ u, deletionCompleteGibbsWeight bad (raw a) u ∂ρ)
    (hSmall : M * (((2 * cap : ℕ) : ℝ) * (4 * Real.pi * clearance ^ 3)) < 1)
    (R : I → (I → X) → ℝ) (ε : ℝ≥0∞) :
    let π := (ρ).withDensity (fun u ↦ ENNReal.ofReal (deletionNormalizedDensity ρ
      (deletionCompleteGibbsWeight bad (raw a)) u))
    let φ := @deletionRetainedRemainder I X
    let A (i : I) := {u : I → X | u i ∈ U}
    let q (i : I) := ∫ x in U, norm i (a, x)
    let e := M * (((2 * cap : ℕ) : ℝ) * (4 * Real.pi * clearance ^ 3))
    (hπ : IsProbabilityMeasure π) →
    let _ : IsProbabilityMeasure π := hπ
    (hInt : ∀ i, Integrable (R i) π) →
    (∀ i, 0 ≤ᵐ[π] R i) →
    (∀ i ∈ eligible, 0 < q i →
      SignedMeasure.totalVariation
        ((π.withDensityᵥ (R i)).map (φ i) - (π.withDensityᵥ (fun _ ↦ (1 : ℝ))).map (φ i)) univ ≤ ε) →
    let Q (i : I) := π.withDensity (fun u ↦ ENNReal.ofReal (R i u))
    let _ (i : I) : IsFiniteMeasure (Q i) := isFiniteMeasure_withDensity_ofReal (hInt i).2
    ((∑ i ∈ eligible, (K i ∘ₘ ((π.restrict (A i)).map (φ i))).toSignedMeasure) -
      ∑ i ∈ eligible, q i • (K i ∘ₘ (Q i).map (φ i)).toSignedMeasure).totalVariation univ ≤
        ENNReal.ofReal ((eligible.card : ℝ) * e) +
          ENNReal.ofReal (∑ i ∈ eligible, q i) * ε := by
  intro π φ A q e hπ _ hInt hNonneg hTV Q _
  exact s.warmTransportHeldGibbsHitMixture_readoutVariation_le t all hAll hFrozen v r reg clearance cap visitors
    fill a eligible K hU hs₀ hs hM₀ hM hPart hSmall
    (fun i ↦ (K i ∘ₘ (Q i).map (φ i)).toSignedMeasure) ε hπ (fun i hi hqi ↦
      deletionMarkovReadout_ofDensityVariation_le π (φ i) (measurable_deletionRetainedRemainder i)
        (K i) (hInt i) (hNonneg i) (hTV i hi hqi))

end
end BoseEinstein.OpenArmWholePeriodStitch
