import BoseEinstein.WarmSparsePressureFromNativeAuxiliary
import BoseEinstein.WarmTransportVisitorSparseCut
import BoseEinstein.WarmTransportRoundedJointSeparation
import BoseEinstein.WarmTransportVisitorSparsePressure

/-! Ordered canonical warm pressure and the shifted moments at the actual cut. -/

namespace BoseEinstein

open Filter Set MeasureTheory OAI.HardSphere GoodSiteRouting GoodSiteWitness
open scoped Topology ENNReal

open private continuous_sparseTorusEnvelopeReal_cold from BoseEinstein.SparseFieldBoundedColdUniformSmoothing
open private sparseTorusEnvelopeReal_mem_Icc from BoseEinstein.SparseThinPressureMesh

noncomputable section

/-- The reference particle sector is one of the competitors in the
fugacity-shifted static-pressure maximum. -/
theorem canonicalStaticFieldPressure_le_sectorMaximum (b : Box) (v : Interaction)
    (T : Temperature) {f : Torus b.side → ℝ} (hf : Measurable f)
    {C : ℝ} (hC : ∀ x, |f x| ≤ C) (hZ : 0 < interactionPartitionFunction b v T)
    (s μ : ℝ) :
    canonicalStaticFieldPressure b v T f s ≤ T.val * Real.log (staticFieldMaxSectorRatio b v T f s μ) := by
  have hRef := staticFieldSectorRatio_log b v T hf hC s μ b.particles hZ hZ
  change T.val * Real.log (staticFieldSectorRatio b v T f s μ b.particles) =
    canonicalStaticFieldPressure b v T f s - (canonicalFreeEnergy b v T -
      canonicalFreeEnergy b v T + μ * ((b.particles : ℝ) - b.particles)) at hRef
  simp only [sub_self, mul_zero, add_zero, sub_zero] at hRef
  rw [← hRef]
  exact mul_le_mul_of_nonneg_left
    (Real.log_le_log (staticFieldSectorRatio_pos b v T hf hC s μ b.particles hZ hZ)
      (staticFieldSectorRatio_le_max b v T f s μ (Fin.last b.particles))) T.property.le

/-- The widened static pressure and the original cut envelope share the
same mass budget. Every remaining-particle sector uses its own physical
canonical cut law, with the removed particles charged by their exact ratio. -/
def WarmRoundedWitnessSparseCutBound (gain massDensity cut : ℝ)
    (b : Box) (v : Interaction) (T : Temperature) (μ : ℝ)
    {m : ℕ} (S : Finset (Child m)) : Prop :=
  let r := torusMeshWidth b.side m
  let R := (Real.pi / 2) * r
  let z (i : S) := torusMeshCenter b.side i.val
  let mass := massDensity * ((S.card : ℝ) * r ^ 3)
  canonicalStaticFieldPressure b v T
    (fun x ↦ (gain / R ^ 2) * sparseTorusEnvelopeReal b.side R z x) 1 ≤ gain / R ^ 2 * mass ∧
  ∀ k ≤ b.particles, ∀ t ∈ Icc (0 : ℝ) (cut * min 1 (T.val⁻¹ / r ^ 2)),
    ENNReal.ofReal (canonicalShiftedRemovalActivity b v T μ k) *
      (∫⁻ X, ENNReal.ofReal (Real.exp (t * cutFieldSum (b.withParticles (b.particles - k))
        (sparseTorusEnvelopeReal b.side r z) X))
        ∂canonicalCutLaw (b.withParticles (b.particles - k)) v T) ≤
      ENNReal.ofReal (Real.exp (2 * Real.exp 1 * t * mass))

set_option maxHeartbeats 2200000 in
/-- On every balanced rounded witness, the broadened max-sector pressure
controls the exact canonical pressure and the occupied time-cut moments
with one smallness constant, simultaneously for all removed sectors. -/
theorem exists_eventually_roundedWarmSparseCutBound_of_pressure
    (v : Interaction) (ρ : ℕ → ℝ) (T : ℕ → Temperature) (hρ : ∀ i, 0 < ρ i)
    (hρ₀ : Tendsto ρ atTop (𝓝 0)) {θ : ℝ} (hθ : 0 < θ) (hθ₁ : θ < 1)
    (hWarm : Tendsto (fun i ↦ (T i).val / idealTemperature (ρ i)) atTop (𝓝 θ))
    {base : ℕ} (hBase : 0 < base) (ζ : ℝ) {gain massDensity : ℝ}
    (hGain : 0 < gain) (coarseMultiplier : ℝ := 4) :
    ∃ cut > 0,
      EventuallyColdRoundedWitnesses v ρ T hρ base ζ
        (fun b w τ _ μ _ S ↦ coldNativeUpperSparsePressureBound b w τ S gain μ massDensity) coarseMultiplier →
      EventuallyColdRoundedWitnesses v ρ T hρ base ζ
        (fun b w τ _ μ _ S ↦ WarmRoundedWitnessSparseCutBound gain massDensity cut b w τ μ S) coarseMultiplier := by
  obtain ⟨cut, hCut, hCutLaw⟩ := exists_eventually_canonicalWarmSparseCut_of_pressure v ρ T hρ hρ₀ hθ hθ₁ hWarm
    (A := 54) (by norm_num) ζ hGain
  refine ⟨cut, hCut, ?_⟩
  intro hPressure
  have hPart := eventually_scaledCanonicalRemovalRatio_rpow_le v ρ T hρ hρ₀ hθ.le hθ₁ hWarm
  have hHealing := tendsto_densityDilationHealingLength v ρ hρ hρ₀
  unfold EventuallyColdRoundedWitnesses at hPressure ⊢
  filter_upwards [hPressure, eventually_ge_atTop (1 : ℝ)] with nominal hNominalPressure hNominal
  have hScale := hHealing.eventually_ge_atTop ((Real.pi / 2) * ((base : ℝ) * nominal))
  filter_upwards [hNominalPressure, hPart, hCutLaw, hScale] with i hiPressure hiPart hiCut hiScale
  have hSide := (tendsto_side_thermodynamic 1).comp (tendsto_scaledBox (hρ i))
  filter_upwards [hiPressure, hiPart, hiCut,
    hSide.eventually_gt_atTop (4 * densityDilationHealingLength v (hρ i))]
    with box hbPressure hbPart hbCut hbSide
  intro b w τ K μ mesh m r n L V hV hValid
  let S := subperiodWitnessSites V hValid
  let z (j : S) := torusMeshCenter b.side j.val
  let R := (Real.pi / 2) * r
  let mass := massDensity * ((S.card : ℝ) * r ^ 3)
  let f (x : Torus b.side) := (gain / R ^ 2) * sparseTorusEnvelopeReal b.side R z x
  have hm : 0 < m := mesh.siteCount_pos hBase
  have hMesh : m = n * L := by
    change base ^ (mesh.fineLevel + mesh.coarseLevel) = base ^ mesh.coarseLevel * base ^ mesh.fineLevel
    rw [Nat.add_comm, pow_add]
  have hRound : r ∈ Ico nominal ((base : ℝ) * nominal) := by
    change torusMeshWidth b.side mesh.siteCount ∈ Ico nominal ((base : ℝ) * nominal)
    rw [mesh.torusMeshWidth_siteCount hBase]
    exact mesh.fineSide_mem
  have hr : 0 < r := zero_lt_one.trans_le (hNominal.trans hRound.1)
  have hR : 0 < R := mul_pos (by positivity) hr
  have hRK : R ≤ K :=
    (mul_le_mul_of_nonneg_left hRound.2.le (by positivity)).trans hiScale
  have hP : τ.val * Real.log (staticFieldMaxSectorRatio b w τ f 1 μ) ≤ gain / R ^ 2 * mass :=
    hbPressure mesh V hV hValid
  have hf : Measurable f := ((continuous_sparseTorusEnvelopeReal_cold b.side R z).const_mul _).measurable
  have hGain₀ : 0 ≤ gain / R ^ 2 := div_nonneg hGain.le (sq_nonneg _)
  have hBound (x : Torus b.side) : |f x| ≤ (gain / R ^ 2) * (Fintype.card S : ℝ) := by
    have hx := sparseTorusEnvelopeReal_mem_Icc b.side hR z x
    rw [abs_of_nonneg (mul_nonneg hGain₀ hx.1)]
    exact mul_le_mul_of_nonneg_left hx.2 hGain₀
  have hZ : 0 < interactionPartitionFunction b w τ := (hbPart 0 (Nat.zero_le _)).2.1
  refine ⟨(canonicalStaticFieldPressure_le_sectorMaximum b w τ hf hBound hZ 1 μ).trans hP, ?_⟩
  intro k hk t ht
  have hS : 0 < Fintype.card S := by
    rw [Fintype.card_coe, card_subperiodWitnessSites]
    exact Finset.card_pos.mpr hV.1
  let e := (Fintype.equivFin S).symm
  have hGrowth := sparseTorusGrowth_subperiodWitnessSites b.side hm hMesh V hV hValid
  have hGrowthFin := (sparseTorusGrowth_reindex b.side z e r K 54 ζ).2 hGrowth
  have hPressureFin : τ.val * Real.log (staticFieldMaxSectorRatio b w τ
      (fun x ↦ (gain / R ^ 2) * sparseTorusEnvelopeReal b.side R (z ∘ e) x) 1 μ) ≤ gain / R ^ 2 * mass := by
    rw [sparseTorusEnvelopeReal_reindex b.side R z e]
    exact hP
  have hMoment := hbCut hS (z ∘ e) hr hRK hbSide hGrowthFin ht.1 ht.2 hPressureFin k hk
  rw [sparseTorusEnvelopeReal_reindex b.side r z e] at hMoment
  exact hMoment

/-- The physical auxiliary exchange supplies the exact warm static pressure
and time-cut estimate for both interactions with constants fixed before the
three ordered limits. -/
theorem exists_ordered_warmSparseCutBound_of_nativeAuxiliary
    (v : Interaction) (ρ : ℕ → ℝ) (T : ℕ → Temperature) (hρ : ∀ i, 0 < ρ i)
    (hρ₀ : Tendsto ρ atTop (𝓝 0)) {θ : ℝ} (hθ : 0 < θ) (hθ₁ : θ < 1)
    (hWarm : Tendsto (fun i ↦ (T i).val / idealTemperature (ρ i)) atTop (𝓝 θ))
    {base : ℕ} (hBase : 0 < base) {ζ D : ℝ}
    (hζ : 0 ≤ ζ) (hζ₁ : ζ < 1) (hD : 0 ≤ D) (coarseMultiplier : ℝ := 4) :
    ∃ l₀ gain mass cut : ℝ, 0 < l₀ ∧ l₀ < 1 ∧ 0 < gain ∧ 0 ≤ mass ∧ 0 < cut ∧
      (EventuallyColdRoundedWitnesses v ρ T hρ base ζ (ColdRoundedWitnessNativeAuxiliary D l₀ gain) coarseMultiplier →
        EventuallyColdRoundedWitnesses v ρ T hρ base ζ
          (fun b w τ _ μ _ S ↦ WarmRoundedWitnessSparseCutBound gain mass cut b w τ μ S) coarseMultiplier) := by
  obtain ⟨l₀, gain, mass, hl₀, hl₁, hGain, hMass, hPressure⟩ :=
    exists_ordered_warmNativeUpperSparsePressureBound_of_auxiliary v ρ T hρ hρ₀ hθ hθ₁ hWarm hBase hζ hζ₁ hD coarseMultiplier
  obtain ⟨cut, hCut, hMoment⟩ :=
    exists_eventually_roundedWarmSparseCutBound_of_pressure v ρ T hρ hρ₀ hθ hθ₁ hWarm hBase ζ hGain coarseMultiplier
  exact ⟨l₀, gain, mass, cut, hl₀, hl₁, hGain, hMass, hCut, hMoment ∘ hPressure⟩

/-- One physical auxiliary estimate supplies the canonical pressure, the
shifted cut bound, and the joint visitor and close-pair tests on every
balanced rounded warm witness. -/
theorem exists_ordered_warmSparseCutBound_and_jointTests_of_nativeAuxiliary
    (v : Interaction) (ρ : ℕ → ℝ) (T : ℕ → Temperature) (hρ : ∀ i, 0 < ρ i)
    (hρ₀ : Tendsto ρ atTop (𝓝 0)) {θ : ℝ} (hθ : 0 < θ) (hθ₁ : θ < 1)
    (hWarm : Tendsto (fun i ↦ (T i).val / idealTemperature (ρ i)) atTop (𝓝 θ))
    {base : ℕ} (hBase : 0 < base) {ζ D : ℝ}
    (hζ : 0 ≤ ζ) (hζ₁ : ζ < 1) (hD : 0 ≤ D) {p : ℝ≥0∞} (hp : 0 < p) (hp₁ : p ≤ 1) (coarseMultiplier : ℝ := 4) :
    ∃ l₀ gain mass cut : ℝ, 0 < l₀ ∧ l₀ < 1 ∧ 0 < gain ∧ 0 ≤ mass ∧ 0 < cut ∧
      (EventuallyColdRoundedWitnesses v ρ T hρ base ζ (ColdRoundedWitnessNativeAuxiliary D l₀ gain) coarseMultiplier →
        EventuallyColdRoundedWitnesses v ρ T hρ base ζ (fun b w τ _ μ m S ↦
          let r := torusMeshWidth b.side m
          WarmRoundedWitnessSparseCutBound gain mass cut b w τ μ S ∧
          warmTransportMeshPhaseTail b w τ S (w.scatteringLength ^ (1 / 16 : ℝ)) p ∧
          ∀ α : Icc (0 : ℝ) 1, canonicalMarkedLoopMeasure b w τ α
            {ω | ∀ i ∈ S, WarmTransportHalfVisitorFail b τ r ⌊r ^ 10⌋₊ (torusMeshCenter b.side i) ω.1} ≤
              p ^ S.card) coarseMultiplier) := by
  obtain ⟨l₀, gain, mass, hl₀, hl₁, hGain, hMass, hPressure⟩ :=
    exists_ordered_warmNativeUpperSparsePressureBound_of_auxiliary v ρ T hρ hρ₀ hθ hθ₁ hWarm hBase hζ hζ₁ hD coarseMultiplier
  obtain ⟨cut, hCut, hMoment⟩ :=
    exists_eventually_roundedWarmSparseCutBound_of_pressure v ρ T hρ hρ₀ hθ hθ₁ hWarm hBase ζ hGain coarseMultiplier
  refine ⟨l₀, gain, mass, cut, hl₀, hl₁, hGain, hMass, hCut, ?_⟩
  intro hAux
  have hP := hPressure hAux
  have hM := hMoment hP
  have hPhase := eventually_roundedWarmJointPhaseSeparation_of_sparsePressure v ρ T hρ hρ₀ hθ hθ₁ hWarm
    hBase ζ hGain hMass hp hP
  have hVisit := eventually_roundedWarmJointVisitorCap_of_sparsePressure v ρ T hρ hρ₀ hθ hθ₁ hWarm
    hBase ζ hGain hMass hp hp₁ hP
  unfold EventuallyColdRoundedWitnesses at hM hPhase ⊢
  filter_upwards [hM, hPhase, hVisit] with nominal hnM hnPhase hnVisit
  filter_upwards [hnM, hnPhase, hnVisit] with i hiM hiPhase hiVisit
  filter_upwards [hiM, hiPhase, hiVisit] with box hbM hbPhase hbVisit
  intro b w τ K μ mesh m r n L V hV hValid
  refine ⟨hbM mesh V hV hValid, hbPhase mesh V hV hValid, fun α ↦ ?_⟩
  rw [card_subperiodWitnessSites]
  exact hbVisit mesh V hV hValid α

end
end BoseEinstein
