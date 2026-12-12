import BoseEinstein.CanonicalCloseProbeRegions
import BoseEinstein.CanonicalSubperiodPhaseStationarity

/-! # The physical close-pair tail from sparse probe occupation moments -/

namespace BoseEinstein

open MeasureTheory Set GoodSiteRouting
open OAI.HardSphere
open scoped ENNReal Classical

noncomputable section

variable {G : Type*} [AddCommGroup G] [Fintype G] [MeasurableSpace G] [DiscreteMeasurableSpace G]

set_option maxHeartbeats 1600000 in
/-- Part C's random probe comparison on the physical canonical cut. The
chosen child volume is deterministic in each active parent, so the input
moment bound can be verified on each probe before auxiliary averaging. -/
theorem measure_canonicalCutLaw_closePairs_mul_le_of_childProbes
    (b : Box) (v : Interaction) (T : Temperature) {m n k : ℕ} (hm : 0 < m) (hn : 0 < n) (hk : 0 < k)
    (hZ : 0 < interactionPartitionFunction b v T)
    (index : Child n ≃ G) (shape : Finset G) (S : Finset (Child k))
    {R clearance : ℝ} (hClear : clearance < torusMeshWidth b.side (m * n) / 2)
    (q : ℕ) (hGeom : 2 * R + 3 * torusMeshWidth b.side m < (q : ℝ) * torusMeshWidth b.side k)
    (hHome : ∀ i ∈ S, torusMeshCenter b.side i ∈ torusMeshCell b.side i)
    {z : ℝ} (hz : 0 ≤ z) (M : ℝ≥0∞)
    (hMoment : ∀ s (offset : Child m → G), (∫⁻ x, ENNReal.ofReal (Real.exp (z *
        cutProbeCount b (closeChildProbeRegion b.side hn index shape S R s offset) x)) ∂canonicalCutLaw b v T) ≤ M) :
    let base := ((shape.card : ℝ≥0∞) / (Fintype.card G : ℝ≥0∞)) * ENNReal.ofReal (Real.exp (2 * z))
    1 ≤ base →
    canonicalCutLaw b v T {x | ∀ i ∈ S, subperiodConfigurationClosePair b
      (deletionTorusExclusionBall b.side (torusMeshCenter b.side i) R) clearance x} *
      base ^ (S.card ⌈/⌉ ((2 * q + 1) ^ 3 * 8)) ≤ 8 * M := by
  intro base hBase
  let X := Configuration b
  let O := Child m → G
  let A := fun i : Child k ↦ deletionTorusExclusionBall b.side (torusMeshCenter b.side i) R
  let E : Set X := {x | ∀ i ∈ S, subperiodConfigurationClosePair b (A i) clearance x}
  let μ := canonicalCutLaw b v T
  let ν : Measure O := Measure.pi fun _ ↦ uniformChildOffset
  have := isProbabilityMeasure_canonicalLoopMeasure b v T hZ
  have : IsFiniteMeasure μ := by unfold μ canonicalCutLaw; infer_instance
  have : IsProbabilityMeasure (uniformChildOffset : Measure G) := isProbabilityMeasure_uniformChildOffset
  have : IsProbabilityMeasure ν := by unfold ν; infer_instance
  let P (s : Fin 3 → Bool) (u : O) := closeChildProbeRegion b.side hn index shape S R s u
  let score (s : Fin 3 → Bool) (p : X × O) :=
    ENNReal.ofReal (Real.exp (z * cutProbeCount b (P s p.2) p.1))
  let F (s : Fin 3 → Bool) (x : X) := ∫⁻ u, score s (x, u) ∂ν
  let K := S.card ⌈/⌉ ((2 * q + 1) ^ 3 * 8)
  have hE : MeasurableSet E := by
    simp only [E, Set.ofPred_forall]
    exact MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun _ ↦
      measurableSet_subperiodConfigurationClosePair b (measurableSet_deletionTorusExclusionBall b.side _ _) clearance
  have hScore (s : Fin 3 → Bool) : Measurable (score s) := by
    have hSet (i : Fin b.particles) : MeasurableSet {p : X × O | p.1 i ∈ P s p.2} := by
      have hEq : {p : X × O | p.1 i ∈ P s p.2} =
          ⋃ u : O, ({x : X | x i ∈ P s u}) ×ˢ {u} := by
        ext p
        simp only [mem_ofPred_eq, mem_iUnion, mem_prod, mem_singleton_iff]
        exact ⟨fun hp ↦ ⟨p.2, hp, rfl⟩, fun ⟨u, h, hu⟩ ↦ hu ▸ h⟩
      rw [hEq]
      exact MeasurableSet.iUnion fun u ↦ ((measurable_pi_apply i)
        (measurableSet_closeChildProbeRegion b.side hn index shape S R s u)).prod (measurableSet_singleton _)
    have hTerm (i : Fin b.particles) :
        Measurable (fun p : X × O ↦ (P s p.2).indicator (fun _ ↦ (1 : ℝ)) (p.1 i)) := by
      have hEq : (fun p : X × O ↦ (P s p.2).indicator (fun _ ↦ (1 : ℝ)) (p.1 i)) =
          {p : X × O | p.1 i ∈ P s p.2}.indicator (fun _ ↦ (1 : ℝ)) := by
        funext p
        by_cases hp : p.1 i ∈ P s p.2 <;> simp [hp]
      rw [hEq]
      exact measurable_const.indicator (hSet i)
    exact ((Finset.measurable_fun_sum Finset.univ (fun i _ ↦ hTerm i)).const_mul z).exp.ennreal_ofReal
  have hF (s : Fin 3 → Bool) : Measurable (F s) := (hScore s).lintegral_prod_right'
  have hFBound (s : Fin 3 → Bool) : (∫⁻ x, F s x ∂μ) ≤ M := by
    calc
      _ = ∫⁻ p, score s p ∂μ.prod ν := (lintegral_prod _ (hScore s).aemeasurable).symm
      _ = ∫⁻ u, ∫⁻ x, score s (x, u) ∂μ ∂ν := lintegral_prod_symm' _ (hScore s)
      _ ≤ ∫⁻ _ : O, M ∂ν := lintegral_mono (hMoment s)
      _ = M := by rw [lintegral_const, measure_univ, mul_one]
  have hLower (x : X) (hx : x ∈ E) : base ^ K ≤ ∑ s, F s x := by
    obtain ⟨s, J, hJS, hJ, child, hInj, left, right, hWitness⟩ :=
      exists_closePair_common_shift_distinct_parents b hm hn hk S x hClear q hGeom hHome hx
    let parent : J ↪ Child m := ⟨shiftedMeshParent hn ∘ child, hInj⟩
    let Jp := (Finset.univ : Finset J).map parent
    let atChild (p : Child m) : G :=
      if h : p ∈ range parent then index (shiftedMeshChild hn (child h.choose)) else 0
    have hChild (i : J) : atChild (parent i) = index (shiftedMeshChild hn (child i)) := by
      have h : parent i ∈ range parent := ⟨i, rfl⟩
      unfold atChild
      rw [dite_eq_left h]
      rw [parent.injective h.choose_spec]
    let B : Set O := {u | ∀ p ∈ Jp, atChild p ∈ translatedChildSubset shape (u p)}
    have hB : MeasurableSet B := MeasurableSet.of_discrete
    have hProb : ν B = ((shape.card : ℝ≥0∞) / (Fintype.card G : ℝ≥0∞)) ^ J.card := by
      rw [show ν B = _ from measure_pi_translatedChildSubset_all_included shape Jp atChild]
      simp [Jp]
    let c := ENNReal.ofReal (Real.exp (z * (2 * J.card : ℝ)))
    have hPoint (u : O) : B.indicator (fun _ ↦ c) u ≤ score s (x, u) := by
      by_cases hu : u ∈ B
      · rw [indicator_of_mem hu]
        have hSel (i : J) : index (shiftedMeshChild hn (child i)) ∈
            translatedChildSubset shape (u (shiftedMeshParent hn (child i))) := by
          have h := hu (parent i) (Finset.mem_map.mpr ⟨i, Finset.mem_univ _, rfl⟩)
          rw [hChild] at h
          exact h
        exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
          (two_mul_card_le_closeChildProbeCount b hm hn index shape S J hJS R s u x child hInj left right
            hWitness hSel) hz))
      · rw [indicator_of_notMem hu]
        exact zero_le
    have hPower : c * ν B = base ^ J.card := by
      rw [hProb, show c = (ENNReal.ofReal (Real.exp (2 * z))) ^ J.card from by
        unfold c
        rw [← ENNReal.ofReal_pow (Real.exp_nonneg _), ← Real.exp_nat_mul]
        congr 2
        ring]
      change _ = (_ * _) ^ J.card
      rw [mul_pow, mul_comm]
    have hK : K ≤ J.card :=
      (ceilDiv_le_iff_le_mul (by positivity : 0 < (2 * q + 1) ^ 3 * 8)).mpr hJ
    calc
      _ ≤ base ^ J.card := pow_le_pow_right' hBase hK
      _ = ∫⁻ u, B.indicator (fun _ ↦ c) u ∂ν := by rw [lintegral_indicator_const hB, hPower]
      _ ≤ F s x := lintegral_mono hPoint
      _ ≤ _ := Finset.single_le_sum (f := fun s ↦ F s x) (fun _ _ ↦ zero_le) (Finset.mem_univ s)
  calc
    _ = ∫⁻ x, E.indicator (fun _ ↦ base ^ K) x ∂μ := by
      rw [lintegral_indicator_const hE, mul_comm]
    _ ≤ ∫⁻ x, ∑ s, F s x ∂μ := by
      apply lintegral_mono
      intro x
      by_cases hx : x ∈ E
      · rw [indicator_of_mem hx]
        exact hLower x hx
      · rw [indicator_of_notMem hx]
        exact zero_le
    _ = ∑ s, ∫⁻ x, F s x ∂μ := lintegral_finsetSum _ (fun s _ ↦ hF s)
    _ ≤ ∑ _ : Fin 3 → Bool, M := Finset.sum_le_sum fun s _ ↦ hFBound s
    _ = _ := by simp

/-- The same sparse probe moment bound controls the physical test at
each active cut. The open test balls are contained in the closed balls
used to build the probes. -/
theorem measure_canonicalSubperiod_closeFailure_mul_le_of_childProbes
    (b : Box) (v : Interaction) (T : Temperature) {l r : ℝ} (hl : 0 < l) (hr : 0 < r)
    (ht : l + r = T.val⁻¹ / 2) (hZ : 0 < interactionPartitionFunction b v T)
    {m n k : ℕ} (hm : 0 < m) (hn : 0 < n) (hk : 0 < k)
    (index : Child n ≃ G) (shape : Finset G) (S : Finset (Child k))
    (radius regularity clearance : ℝ) (anchorCap visitorCap : ℕ)
    (hClear : clearance < torusMeshWidth b.side (m * n) / 2) (q : ℕ)
    (hGeom : 2 * (200 * radius) + 3 * torusMeshWidth b.side m < (q : ℝ) * torusMeshWidth b.side k)
    (hHome : ∀ i ∈ S, torusMeshCenter b.side i ∈ torusMeshCell b.side i)
    {z : ℝ} (hz : 0 ≤ z) (M : ℝ≥0∞)
    (hMoment : ∀ s (offset : Child m → G), (∫⁻ x, ENNReal.ofReal (Real.exp (z * cutProbeCount b
        (closeChildProbeRegion b.side hn index shape S (200 * radius) s offset) x)) ∂canonicalCutLaw b v T) ≤ M)
    (phase : Fin 3) :
    let base := ((shape.card : ℝ≥0∞) / (Fintype.card G : ℝ≥0∞)) * ENNReal.ofReal (Real.exp (2 * z))
    1 ≤ base →
    canonicalSubperiodLiftedMeasure b v T l hr {p | ∀ i ∈ S,
      canonicalSubperiodSiteCloseFailure b r radius regularity clearance anchorCap visitorCap phase i p} *
      base ^ (S.card ⌈/⌉ ((2 * q + 1) ^ 3 * 8)) ≤ 8 * M := by
  intro base hBase
  rw [measure_canonicalSubperiodLiftedMeasure_closeFailure_eq_cutLaw b v T hl hr ht hZ radius regularity
    clearance anchorCap visitorCap S phase]
  refine (mul_le_mul' (measure_mono ?_) le_rfl).trans
    (measure_canonicalCutLaw_closePairs_mul_le_of_childProbes b v T hm hn hk hZ index shape S hClear q
      hGeom hHome hz M hMoment hBase)
  intro x hx i hi
  obtain ⟨j, j', hh, h₁, h₂, h₃⟩ := hx i hi
  exact ⟨j, j', hh, (show _ < 200 * radius from h₁).le, (show _ < 200 * radius from h₂).le, h₃⟩

/-- A uniform per-site occupation moment gives a geometric joint
failure bound once the weighted probability of selecting a child
dominates the moment cost after the packing loss. -/
theorem closeProbe_geometricRate {N D : ℕ} (hN : 0 < N) (hD : 0 < D)
    {mass base M p : ℝ≥0∞} (hBase : 1 ≤ base) (hFin : base ≠ ∞)
    (hMoment : mass * base ^ (N ⌈/⌉ D) ≤ 8 * M ^ N)
    (hScale : 8 * M ≤ p * base ^ (1 / (D : ℝ))) :
    mass ≤ p ^ N := by
  let t := base ^ (1 / (D : ℝ))
  have ht : 1 ≤ t := by
    exact (ENNReal.one_rpow _).symm.trans_le (ENNReal.rpow_le_rpow hBase (by positivity))
  have htN : t ^ N ≠ ∞ := ENNReal.pow_ne_top (ENNReal.rpow_ne_top_of_nonneg (by positivity) hFin)
  have ht₀ : t ^ N ≠ 0 := (ENNReal.pow_pos (zero_lt_one.trans_le ht) _).ne'
  have hNat : N ≤ D * (N ⌈/⌉ D) := (ceilDiv_le_iff_le_mul hD).mp le_rfl
  have hReal : (N : ℝ) / (D : ℝ) ≤ ((N ⌈/⌉ D : ℕ) : ℝ) := by
    apply (div_le_iff₀ (Nat.cast_pos.mpr hD)).mpr
    rw [mul_comm]
    exact_mod_cast hNat
  have hPow : t ^ N ≤ base ^ (N ⌈/⌉ D) := by
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_natCast, show t = base ^ (1 / (D : ℝ)) from rfl,
      ← ENNReal.rpow_mul, one_div, inv_mul_eq_div]
    exact ENNReal.rpow_le_rpow_of_exponent_le hBase hReal
  have h₈ : (8 : ℝ≥0∞) ≤ 8 ^ N := by
    simpa only [pow_one] using pow_le_pow_right' (by norm_num : (1 : ℝ≥0∞) ≤ 8) hN
  have hFinal : mass * t ^ N ≤ p ^ N * t ^ N := calc
    _ ≤ mass * base ^ (N ⌈/⌉ D) := mul_le_mul' le_rfl hPow
    _ ≤ 8 * M ^ N := hMoment
    _ ≤ (8 * M) ^ N := by rw [mul_pow]; exact mul_le_mul' h₈ le_rfl
    _ ≤ (p * t) ^ N := pow_le_pow_left' hScale _
    _ = _ := mul_pow _ _ _
  have hDiv := (ENNReal.le_div_iff_mul_le (.inl ht₀) (.inl htN)).mpr hFinal
  rwa [ENNReal.mul_div_cancel_right ht₀ htN] at hDiv

/-- Geometric site tails at all three physical cuts, using the same
zero-field occupation moment premise for the actual sparse probes. -/
theorem measure_canonicalSubperiod_closeFailure_le_pow_of_childProbes
    (b : Box) (v : Interaction) (T : Temperature) {l r : ℝ} (hl : 0 < l) (hr : 0 < r)
    (ht : l + r = T.val⁻¹ / 2) (hZ : 0 < interactionPartitionFunction b v T)
    {m n k : ℕ} (hm : 0 < m) (hn : 0 < n) (hk : 0 < k)
    (index : Child n ≃ G) (shape : Finset G) (S : Finset (Child k)) (hS : S.Nonempty)
    (radius regularity clearance : ℝ) (anchorCap visitorCap : ℕ)
    (hClear : clearance < torusMeshWidth b.side (m * n) / 2) (q : ℕ)
    (hGeom : 2 * (200 * radius) + 3 * torusMeshWidth b.side m < (q : ℝ) * torusMeshWidth b.side k)
    (hHome : ∀ i ∈ S, torusMeshCenter b.side i ∈ torusMeshCell b.side i)
    {z : ℝ} (hz : 0 ≤ z) (M p : ℝ≥0∞)
    (hMoment : ∀ s (offset : Child m → G), (∫⁻ x, ENNReal.ofReal (Real.exp (z * cutProbeCount b
        (closeChildProbeRegion b.side hn index shape S (200 * radius) s offset) x)) ∂canonicalCutLaw b v T) ≤ M ^ S.card) :
    let base := ((shape.card : ℝ≥0∞) / (Fintype.card G : ℝ≥0∞)) * ENNReal.ofReal (Real.exp (2 * z))
    1 ≤ base → 8 * M ≤ p * base ^ (1 / (((2 * q + 1) ^ 3 * 8 : ℕ) : ℝ)) →
    ∀ phase, canonicalSubperiodLiftedMeasure b v T l hr {x | ∀ i ∈ S,
      canonicalSubperiodSiteCloseFailure b r radius regularity clearance anchorCap visitorCap phase i x} ≤ p ^ S.card := by
  intro base hBase hScale phase
  have hFin : base ≠ ∞ := ENNReal.mul_ne_top
    (ENNReal.div_ne_top (ENNReal.natCast_ne_top _) (by exact_mod_cast Fintype.card_ne_zero)) ENNReal.ofReal_ne_top
  exact closeProbe_geometricRate (Finset.card_pos.mpr hS) (by positivity) hBase hFin
    (measure_canonicalSubperiod_closeFailure_mul_le_of_childProbes b v T hl hr ht hZ hm hn hk
      index shape S radius regularity clearance anchorCap visitorCap hClear q hGeom hHome hz
      (M ^ S.card) hMoment phase hBase) hScale

end
end BoseEinstein
