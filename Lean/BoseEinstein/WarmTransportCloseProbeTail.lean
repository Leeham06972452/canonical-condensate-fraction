import BoseEinstein.WarmTransportJointSeparation
import BoseEinstein.ColdNativeUpperSitePressure

/-! The thin occupation probes at a fixed positive warm duration. -/

namespace BoseEinstein

open Filter MeasureTheory Set GoodSiteRouting GoodSiteWitness
open OAI.HardSphere OAI.HardSphere.Wiener
open scoped Classical ENNReal Topology

open private sparseMeshCenter_mem from BoseEinstein.SparseFieldTorusSmoothingMesh

noncomputable section

set_option maxHeartbeats 2000000 in
/-- A localized coefficient estimate at any admissible positive duration
gives the geometric joint tail on the two actual warm cuts. The same
duration can be fixed uniformly on a warm temperature interval. -/
theorem exists_eventually_warmTransportPhaseClosePairs_le_of_probeKernel
    {t : ℝ} (ht : 0 < t) :
    ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ≥0∞, C ≠ ∞ ∧
      ∀ (Y : ℝ) {p : ℝ≥0∞}, 0 < p →
      ∀ᶠ u : ℝ in 𝓝[>] 0, ∀ (b : Box) (v : Interaction) (T : Temperature),
        1 ≤ b.side.val → t ≤ b.side.val ^ 2 → 0 < interactionPartitionFunction b v T →
        t + t < T.val⁻¹ / 2 → ∀ {m : ℕ}, 0 < m → 2 ≤ torusMeshWidth b.side m →
        ∀ (S : Finset (Child m)) [Nonempty S],
        coldNativeUpperSiteDegreeBounds b v T S (t + t) (4 * t + 4 * t)
          (202 * torusMeshWidth b.side m) (2 * c) (4 * t + 4 * t)
          (ENNReal.ofReal (u ^ (1 / 200 : ℝ)) * C) Y →
        ∀ (α : Icc (0 : ℝ) 1) (phase : Time),
        canonicalMarkedLoopMeasure b v T α {z | ∀ i ∈ S, canonicalPhaseClosePair b phase
          (warmTransportOpenSiteBall b (torusMeshWidth b.side m) (torusMeshCenter b.side i))
          (u ^ (1 / 16 : ℝ)) (canonicalLoopHalfPath b T false z.1)} ≤ p ^ S.card := by
  obtain ⟨c, hc, C, hC, hBridge⟩ := exists_bridgeEndpointKernel_physicalThinCloseProbe_le_localizedHeat
    ht (W := 3) (by norm_num)
  refine ⟨c, hc, C, hC, fun Y p hp ↦ ?_⟩
  let M : ℝ≥0∞ := 2 * ENNReal.ofReal (Real.exp Y)
  have hM : M ≠ ∞ := ENNReal.mul_ne_top (by norm_num) ENNReal.ofReal_ne_top
  let packing : ℕ := (2 * 402 + 1) ^ 3 * 8
  filter_upwards [eventually_closeProbeParameters_dominate_packing (W := 1 / 2) (by norm_num)
    packing (by decide) hM hp, eventually_closeProbeClearance_uniform_parentMesh] with u hParms hClear
  intro b v T hSide hHeatSide hZ htShort m hm hWidth S hS hDegree α phase
  let parent := ⌈b.side.val⌉₊
  let n := closeProbeSubdivision u
  let j := closeProbeSelectedCount u
  let z := closeProbeTilt u
  let r := torusMeshWidth b.side m
  let clearance := u ^ (1 / 16 : ℝ)
  let time := subperiodCutTime t t ht ht
  let h := 4 * t + 4 * t
  let ψ (x : Torus b.side) := Real.exp (-(2 * c) * coldCoverDistance b.side (202 * r)
    (fun i : S ↦ torusMeshCenter b.side i.val) x ^ 2 / h)
  let q := ENNReal.ofReal (u ^ (1 / 200 : ℝ)) * C
  obtain ⟨hn, _, hj, hz, _, hGain, hScale, hThin⟩ := hParms
  let : NeZero (n ^ 3) := ⟨(pow_pos hn 3).ne'⟩
  let : MeasurableSpace (ZMod (n ^ 3)) := ⊤
  let : DiscreteMeasurableSpace (ZMod (n ^ 3)) := ⟨fun _ ↦ trivial⟩
  obtain ⟨index, shape, hShape⟩ := exists_closeProbeCyclicShape hn hj
  obtain ⟨hParent, _, hParentWidth⟩ := closeProbe_parentMeshWidth b.side hSide
  obtain ⟨hCover, hGeom⟩ := closeProbe_parentMeshGeometry b.side hSide hWidth
  have hFraction : ((shape.card : ℝ≥0∞) / (Fintype.card (ZMod (n ^ 3)) : ℝ≥0∞)) =
      ENNReal.ofReal ((j : ℝ) / (n : ℝ) ^ 3) := by
    have hn' : 0 < (n : ℝ) ^ 3 := pow_pos (Nat.cast_pos.mpr hn) 3
    rw [hShape, ZMod.card, ENNReal.ofReal_div_of_pos hn', ← Nat.cast_pow,
      ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]
  have hCharge : ENNReal.ofReal (Real.exp z - 1) * ((shape.card : ℝ≥0∞) /
      (Fintype.card (ZMod (n ^ 3)) : ℝ≥0∞)) * C ≤ q := by
    rw [hFraction, ← ENNReal.ofReal_mul (sub_nonneg.mpr (Real.one_le_exp hz))]
    exact mul_le_mul' (ENNReal.ofReal_le_ofReal (by rw [mul_comm]; exact hThin)) le_rfl
  have hMoment (s : Fin 3 → Bool) (offset : Child parent → ZMod (n ^ 3)) :
      (∫⁻ X, ENNReal.ofReal (Real.exp (z * cutProbeCount b
        (closeChildProbeRegion b.side hn index shape S (200 * r) s offset) X)) ∂canonicalCutLaw b v T) ≤ M ^ S.card := by
    let A := closeChildProbeRegion b.side hn index shape S (200 * r) s offset
    let F := closeProbeArcScore b.side A time z
    have hA : MeasurableSet A := measurableSet_closeChildProbeRegion b.side hn index shape S _ s offset
    have hF : Measurable F := measurable_closeProbeArcScore b.side hA time z
    have hF₀ (ω : ConfigurationPath 1 b.side) : 0 ≤ F ω :=
      mul_nonneg hz (indicator_nonneg (fun _ _ ↦ zero_le_one) _)
    have hψ : Measurable ψ :=
      (((continuous_coldCoverDistance b.side _ _).measurable.pow_const 2).const_mul _ |>.div_const _).exp
    have hB (e : LabelledEndpoints (b.withParticles 1)) :
        bridgeEndpointKernel (b.withParticles 1) (t + t) (fun ω ↦ ENNReal.ofReal (Real.exp (F ω) - 1)) e ≤
          q * coldSingletonLocalizedHeatTest b h ψ e :=
      (hBridge b hHeatSide hParent hn (by linarith only [hParentWidth]) index shape S _ _ hCover s offset z e).trans
        (mul_le_mul' hCharge le_rfl)
    have ht₂ : 0 < t + t := add_pos ht ht
    have hArc := lintegral_canonicalNativeColdArcScore_le_of_closeKernelGeometric b v T α ht₂ htShort
      hF hF₀ h hψ q hB ((S.card : ℝ) * Y) hDegree
    rw [lintegral_canonicalCutLaw_closeProbe_eq_nativeArcMoment b v T hZ ht₂ htShort time hA z]
    refine hArc.trans ?_
    have hN : 1 ≤ S.card := by
      obtain ⟨i⟩ := hS
      exact Finset.card_pos.mpr ⟨i.val, i.property⟩
    rw [Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 2), Real.exp_nat_mul,
      ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (Real.exp_nonneg _), mul_pow, mul_comm]
    exact mul_le_mul' (by simpa only [pow_one, ENNReal.ofReal_ofNat] using
      (pow_le_pow_right₀ (by norm_num : (1 : ℝ≥0∞) ≤ 2) hN)) le_rfl
  let base := ((shape.card : ℝ≥0∞) / (Fintype.card (ZMod (n ^ 3)) : ℝ≥0∞)) *
    ENNReal.ofReal (Real.exp (2 * z))
  have hBase : base = ENNReal.ofReal ((j : ℝ) / (n : ℝ) ^ 3 * Real.exp (2 * z)) := by
    dsimp only [base]
    rw [hFraction, ENNReal.ofReal_mul (by positivity)]
  have hBase₁ : 1 ≤ base := hBase.symm ▸ hGain
  have hBaseSmall : 8 * M ≤ p * base ^ (1 / (packing : ℝ)) := by rw [hBase]; exact hScale
  have hS₀ : 0 < S.card := by
    obtain ⟨i⟩ := hS
    exact Finset.card_pos.mpr ⟨i.val, i.property⟩
  have hProbe := measure_canonicalCutLaw_closePairs_mul_le_of_childProbes b v T hParent hn hm hZ index shape S
    (hClear b.side hSide) 402 hGeom (fun i _ ↦ sparseMeshCenter_mem b.side hm i) hz (M ^ S.card) hMoment hBase₁
  rw [measure_warmTransportAllPhaseClosePairs_eq_cutLaw b v T α hZ S _ r clearance phase]
  refine (measure_mono ?_).trans (closeProbe_geometricRate hS₀ (by decide : 0 < packing) hBase₁
    (hBase ▸ ENNReal.ofReal_ne_top) hProbe hBaseSmall)
  intro X hX i hi
  obtain ⟨j, k, hjk, hj, hk, hd⟩ := hX i hi
  exact ⟨j, k, hjk, (show _ < 200 * r from hj).le, (show _ < 200 * r from hk).le, hd⟩

end
end BoseEinstein
