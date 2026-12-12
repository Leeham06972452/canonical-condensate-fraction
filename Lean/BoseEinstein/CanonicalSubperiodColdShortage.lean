import BoseEinstein.CanonicalColdEligibleSupply
import BoseEinstein.CanonicalSubperiodJointColdArcs
import BoseEinstein.CanonicalSubperiodJointShortCount

/-! Cold-cut supply bounds for the actual joint physical shortage event. -/
namespace BoseEinstein

open MeasureTheory Set GoodSiteRouting OAI.HardSphere OAI.HardSphere.Wiener OAI.HardSphere.PathCutoff
open scoped ENNReal Classical

open private coldLiftPosition coldOutwardPath coldLiftPosition_project coldOutwardPath_zero_ae
  from BoseEinstein.CanonicalColdEligibleSupply

noncomputable section

set_option synthInstance.maxSize 512

variable (b : Box) (v : Interaction) (T : Temperature)
local notation "I" => Fin b.particles
local notation "Arm" => I × Fin 2
local notation "Path" => ConfigurationPath 1 b.side
local notation "Lift" => CanonicalSubperiodArmArray b

private theorem reverseSubperiodProjectedArms_involutive :
    Function.Involutive (reverseSubperiodProjectedArms b) := by
  intro g
  funext j
  exact reverseConfigurationPath_reverse 1 b.side (g j)

set_option maxHeartbeats 1100000 in
/-- Each full short window at the cold origin supplies a pair of short
projected arms at the same marked position. -/
theorem canonicalColdShortDiameterEligible_card_le_projected_ae {r : ℝ} (hr : 0 < r)
    (hrβ : r < T.val⁻¹ / 2) (A : Set (Torus b.side)) (R : ℝ) :
    ∀ᵐ p ∂canonicalLoopMeasure b v T,
      (canonicalColdShortDiameterEligibleLabels b T r hr hrβ A R p).card ≤
        canonicalSubperiodProjectedShortCount b A R (reverseSubperiodProjectedArms b
          (canonicalLoopColdArmArray b T (canonicalColdArmClock T r hr hrβ) p)) := by
  filter_upwards [coldOutwardPath_zero_ae b T r hr hrβ v true] with p hZero
  let g := canonicalLoopColdArmArray b T (canonicalColdArmClock T r hr hrβ) p
  have hPos (i : I) : reverseSubperiodProjectedArms b g (i, 0) 1 0 = canonicalCutConfiguration b p i := by
    change g (i, 0) (reverseTime 1) 0 = _
    rw [reverseTime_one, canonicalLoopColdArmArray_apply b T hr hrβ (p, fun _ ↦ true)]
    exact congrFun hZero i
  unfold canonicalSubperiodProjectedShortCount
  apply Finset.card_le_card
  intro i hi
  rw [canonicalColdShortDiameterEligibleLabels, Finset.mem_filter, canonicalColdCutLabels,
    Finset.mem_filter] at hi
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
  · rw [hPos i]
    exact hi.1.2
  · rintro d ⟨u, w, hWide⟩
    let j := decide (d = 0)
    change R < torusDistance b.side (g (i, d) (reverseTime u) 0) (g (i, d) (reverseTime w) 0) at hWide
    rw [canonicalLoopColdArmArray_apply b T hr hrβ (p, fun _ ↦ true),
      canonicalLoopColdArmArray_apply b T hr hrβ (p, fun _ ↦ true)] at hWide
    change R < torusDistance b.side (coldOutwardPath b T r hr hrβ j p (reverseTime u) i)
      (coldOutwardPath b T r hr hrβ j p (reverseTime w) i) at hWide
    rw [← coldLiftPosition_project, ← coldLiftPosition_project] at hWide
    rw [torusDistance_comm] at hWide
    exact hi.2 ⟨j, j, reverseTime u, reverseTime w, hWide.trans_le
      (torusDistance_project_le_openArmLiftedNorm b.side _ _)⟩

variable (l : ℝ) {r : ℝ} (hr : 0 < r) (radius regularity clearance : ℝ) (anchorCap visitorCap : ℕ)
local notation "D" => canonicalSubperiodFreezeData b r radius regularity clearance anchorCap visitorCap

set_option maxHeartbeats 1450000 in
/-- A simultaneous actual short-arm shortage is bounded by the joint
full-window shortage at the canonical cold cut on the same physical regions. -/
theorem measure_canonicalSubperiodJointShortage_le_cold {J : Type*} [Finite J]
    (hl : 0 < l) (ht : l + r = T.val⁻¹ / 2) (hrβ : r < T.val⁻¹ / 2)
    (hRadius : 0 ≤ radius) (hSide : radius / 8 < b.side.val / 2)
    (S : Finset J) (A : J → Set (Torus b.side)) (hA : ∀ j ∈ S, MeasurableSet (A j)) (quota : J → ℝ) :
    canonicalSubperiodLiftedMeasure b v T l hr
      {p | ∀ j ∈ S, ((canonicalSubperiodShortTerminalMarks b D (A j) p).card : ℝ) < quota j} ≤
      canonicalLoopMeasure b v T {p | ∀ j ∈ S,
        ((canonicalColdShortDiameterEligibleLabels b T r hr hrβ (A j) (radius / 8) p).card : ℝ) ≤ quota j} := by
  let R := radius / 8
  let μ := canonicalSubperiodLiftedMeasure b v T l hr
  let ν := canonicalLoopMeasure b v T
  let rev := reverseSubperiodProjectedArms b
  let C j g := canonicalSubperiodProjectedShortCount b (A j) R (rev g)
  let H : Set (Arm → Path) := {g | ∀ j ∈ S, (C j g : ℝ) < quota j}
  let f := H.indicator (fun _ ↦ (1 : ℝ≥0∞))
  let P (p : Lift) := rev (openArmProjectTaggedArmArray b.side r p.2)
  let Q := canonicalLoopColdArmArray b T (canonicalColdArmClock T r hr hrβ)
  have hH : MeasurableSet H := by
    rw [show H = ⋂ j ∈ S, {g | (C j g : ℝ) < quota j} by ext g; simp [H]]
    exact S.measurableSet_biInter fun j hj ↦ measurableSet_lt
      ((Measurable.of_discrete : Measurable (fun n : ℕ ↦ (n : ℝ))).comp
        ((measurable_canonicalSubperiodProjectedShortCount b (hA j hj) R).comp
          (measurable_reverseSubperiodProjectedArms b))) measurable_const
  have hf : Measurable f := measurable_const.indicator hH
  have hNames (ρ : Equiv.Perm I) (g : Arm → Path) : f (g ∘ fun q ↦ (ρ q.1, q.2)) = f g := by
    have hRev : rev (g ∘ fun q ↦ (ρ q.1, q.2)) = rev g ∘ (fun q ↦ (ρ q.1, q.2)) := rfl
    simp [f, H, C, hRev, canonicalSubperiodProjectedShortCount_relabel, Set.indicator_apply]
  have hP : Measurable P := (measurable_reverseSubperiodProjectedArms b).comp
    ((measurable_openArmProjectTaggedArmArray b.side r).comp measurable_snd)
  have hQ : Measurable Q := measurable_canonicalLoopColdArmArray b T _
  have hTransfer := lintegral_canonicalSubperiodLiftedMeasure_jointColdArms b v T hl hr ht hrβ hf hNames
  change (∫⁻ p, f (P p) ∂μ) = ∫⁻ p, f (Q p) ∂ν at hTransfer
  rw [← lintegral_map hf hP, ← lintegral_map hf hQ] at hTransfer
  simp only [f, lintegral_indicator hH, setLIntegral_one, Measure.map_apply hP hH,
    Measure.map_apply hQ hH] at hTransfer
  have hPhysical : μ {p | ∀ j ∈ S,
      ((canonicalSubperiodShortTerminalMarks b D (A j) p).card : ℝ) < quota j} = μ (P ⁻¹' H) := by
    have hEach : ∀ᵐ p : Lift ∂μ, ∀ j,
        (canonicalSubperiodShortTerminalMarks b D (A j) p).card =
          canonicalSubperiodProjectedShortCount b (A j) R (openArmProjectTaggedArmArray b.side r p.2) :=
      ae_all_iff.mpr fun j ↦ canonicalSubperiodShortTerminalMarks_card_eq_projected_ae b v T l hr
        radius regularity clearance anchorCap visitorCap hRadius hSide (A j)
    apply measure_congr
    filter_upwards [hEach] with p hp
    have hRev := reverseSubperiodProjectedArms_involutive b (openArmProjectTaggedArmArray b.side r p.2)
    simp only [mem_ofPred_eq, mem_preimage, H, C, P, rev, hRev, hp]
  rw [hPhysical, hTransfer]
  have hCount : ∀ᵐ p ∂ν, ∀ j,
      (canonicalColdShortDiameterEligibleLabels b T r hr hrβ (A j) R p).card ≤ C j (Q p) :=
    ae_all_iff.mpr fun j ↦ canonicalColdShortDiameterEligible_card_le_projected_ae b v T hr hrβ (A j) R
  apply measure_mono_ae
  filter_upwards [hCount] with p hp hLow
  exact fun j hj ↦ (Nat.cast_le.mpr (hp j)).trans (hLow j hj).le

set_option maxHeartbeats 1100000 in
/-- The physical shortage tests on a finite family of trimmed mesh cells
obey the cold cut-pressure and lifted-diameter bound on their union. -/
theorem measure_canonicalSubperiodJointSiteShortage_le_exp
    (a : {a : ℝ // 0 < a}) (hZ : 0 < interactionPartitionFunction b (.hardSphere a) T)
    (hl : 0 < l) (ht : l + r = T.val⁻¹ / 2) (hrβ : r < T.val⁻¹ / 2)
    (hRadius : 0 ≤ radius) (hSide : radius / 8 < b.side.val / 2)
    {m : ℕ} (hm : 0 < m) (S : Finset (Child m)) (quota k n B : ℝ)
    (hu : (S.card : ℝ) * quota + k ≤ n)
    {η : Torus b.side → ℝ} (hηm : Measurable η) (hη : ∀ x, η x ∈ Icc (0 : ℝ) 1) :
    let U := ⋃ j ∈ S, torusTrimmedMeshCell b.side j (1 / 4)
    (∀ x ∉ U, η x = 0) →
    (∫ X, Real.exp (-cutFieldSum b (fun x ↦ η x ^ 2) X) ∂canonicalCutLaw b (.hardSphere a) T)
      ≤ Real.exp (-B) →
    ∀ {z M : ℝ}, 0 ≤ z →
    (∫⁻ ω, ENNReal.ofReal (Real.exp (z *
        ((canonicalHalfTestedLabels b (coldOutwardDiameterTest b U ((radius / 8) / 2)) ω).card : ℝ)))
        ∂(freePathLaw b.particles b.side r).withDensity (canonicalColdArcDensity b a T r)) ≤
      ENNReal.ofReal (Real.exp M) →
    canonicalSubperiodLiftedMeasure b (.hardSphere a) T l hr
      {p | ∀ j ∈ S, canonicalSubperiodSiteShortageFailure b r radius regularity clearance
        anchorCap visitorCap quota j p} ≤
      ENNReal.ofReal (Real.exp (n - B)) + 2 * ENNReal.ofReal (Real.exp (M - z * (k / 2))) := by
  intro U hSupport hLaplace z M hz hMoment
  let A (j : Child m) := torusTrimmedMeshCell b.side j (1 / 4)
  have hA : ∀ j ∈ S, MeasurableSet (A j) := fun j _ ↦ measurableSet_torusTrimmedMeshCell b.side j _
  have hDisjoint : (↑S : Set (Child m)).PairwiseDisjoint A := fun _ _ _ _ hij ↦
    pairwise_disjoint_torusTrimmedMeshCell b.side hm (by norm_num : (0 : ℝ) ≤ 1 / 4) hij
  refine (measure_canonicalSubperiodJointShortage_le_cold b (.hardSphere a) T l hr
    radius regularity clearance anchorCap visitorCap hl ht hrβ hRadius hSide S A hA (fun _ ↦ quota)).trans ?_
  have hSum : (∑ j ∈ S, (fun _ : Child m ↦ quota) j) + k ≤ n := by
    simpa only [Finset.sum_const, nsmul_eq_mul] using hu
  exact canonicalLoop_measure_jointColdShortDiameterEligible_le_exp b T r hr hrβ a hZ S A hDisjoint
    hA (by positivity : 0 ≤ radius / 8) (by linarith) (fun _ ↦ quota) k n B hSum
    hηm hη hSupport hLaplace hz hMoment

end
end BoseEinstein
