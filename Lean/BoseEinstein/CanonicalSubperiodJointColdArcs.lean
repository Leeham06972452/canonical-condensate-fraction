import BoseEinstein.CanonicalSubperiodJointProjectedArms
import BoseEinstein.CanonicalSubperiodColdArcReadout
import BoseEinstein.CanonicalWholePeriodCenteredRemoval

/-! The two physical short arms at one cut, jointly placed at the canonical cold origin. -/
namespace BoseEinstein

open MeasureTheory OAI.HardSphere OAI.HardSphere.Wiener OAI.HardSphere.PathCutoff
open scoped ENNReal Classical

open private singletonPartPath from BoseEinstein.OpenArmCanonicalSubperiodProjectedDiameter
open private fixedTwoCutLoopMeasure_refl_first from BoseEinstein.CanonicalWholePeriodCenteredRemoval

noncomputable section

set_option synthInstance.maxSize 512

variable (b : Box) (v : Interaction) (T : Temperature)
local notation "I" => Fin b.particles
local notation "Arm" => I × Fin 2
local notation "Path" => ConfigurationPath 1 b.side
local notation "Perm" => Equiv.Perm I
local notation "Lift" => CanonicalSubperiodArmArray b

/-- The pair of outward canonical prefixes based at the common initial cut.
The second raw half supplies side zero under the half-period shift. -/
def canonicalLoopColdArmArray (u : Time) (p : CanonicalLoopSample b) : Arm → Path :=
  fun j ↦ (singletonPartPath (subperiodHalfAt (singletonBathBranches b (T.val⁻¹ / 2) p)
    (if j.2 = 0 then 1 else 0)) j.1).comp (prefixTime u)

theorem measurable_canonicalLoopColdArmArray (u : Time) : Measurable (canonicalLoopColdArmArray b T u) := by
  apply Measurable.of_eval
  intro j
  exact (configurationPrefix_continuous 1 b.side u).measurable.comp
    ((continuous_restrictConfigurationPath b (fun _ : Fin 1 ↦ j.1)).measurable.comp
      ((measurable_subperiodHalfAt (if j.2 = 0 then 1 else 0)).comp
        (measurable_singletonBathBranches b (T.val⁻¹ / 2))))

theorem canonicalLoopColdArmArray_apply {r : ℝ} (hr : 0 < r) (hrβ : r < T.val⁻¹ / 2)
    (p : CanonicalLoopSample b × (I → Bool)) (i : I) (d : Fin 2) (s : Time) (j : Fin 1) :
    canonicalLoopColdArmArray b T (canonicalColdArmClock T r hr hrβ) p.1 (i, d) s j =
      canonicalMarkedColdArm b T r hr hrβ (decide (d = 0)) p s i := by
  fin_cases d <;> rfl

/-- Reverse every projected singleton arm, keeping its pairing and label. -/
def reverseSubperiodProjectedArms (g : Arm → Path) : Arm → Path :=
  fun j ↦ reverseConfigurationPath 1 b.side (g j)

theorem measurable_reverseSubperiodProjectedArms : Measurable (reverseSubperiodProjectedArms b) :=
  Measurable.of_eval fun j ↦ (reverseConfigurationPath_continuous 1 b.side).measurable.comp
    (measurable_pi_apply j)

private def chronologicalColdArmArray (u : Time) (a : WholePeriodPathArray b) : Arm → Path :=
  fun j ↦ configurationPrefix 1 b.side u
    (if j.2 = 0 then a (false, j.1) else reverseConfigurationPath 1 b.side (a (true, j.1)))

private theorem measurable_chronologicalColdArmArray (u : Time) :
    Measurable (chronologicalColdArmArray b u) := by
  apply Measurable.of_eval
  intro j
  by_cases hj : j.2 = 0
  · simpa only [chronologicalColdArmArray, ite_eq_left hj, ← Function.comp_def] using
      (configurationPrefix_continuous 1 b.side u).measurable.comp
        (measurable_pi_apply (false, j.1))
  · simpa only [chronologicalColdArmArray, ite_eq_right hj, ← Function.comp_def] using
      (configurationPrefix_continuous 1 b.side u).measurable.comp
        ((reverseConfigurationPath_continuous 1 b.side).measurable.comp
          (measurable_pi_apply (true, j.1)))

set_option maxHeartbeats 1400000 in
/-- The canonical joint terminal suffixes, reversed to start at the common
mark, have the joint cold-prefix law for every relabel-invariant test. -/
theorem lintegral_canonicalLoopMeasure_jointOutwardArms {l r : ℝ}
    (hl : 0 < l) (hr : 0 < r) (ht : l + r = T.val⁻¹ / 2) (hrβ : r < T.val⁻¹ / 2)
    {f : (Arm → Path) → ℝ≥0∞} (hf : Measurable f)
    (hNames : ∀ (ρ : Perm) (g : Arm → Path), f (g ∘ fun j ↦ (ρ j.1, j.2)) = f g) :
    (∫⁻ p, f (reverseSubperiodProjectedArms b
      (canonicalLoopTerminalArmArray b (T.val⁻¹ / 2) (subperiodCutTime l r hl hr) p))
      ∂canonicalLoopMeasure b v T) =
      ∫⁻ p, f (canonicalLoopColdArmArray b T (canonicalColdArmClock T r hr hrβ) p)
        ∂canonicalLoopMeasure b v T := by
  let t : {t : ℝ // 0 < t} := ⟨T.val⁻¹ / 2, hr.trans hrβ⟩
  let u := canonicalColdArmClock T r hr hrβ
  let cut := subperiodCutTime l r hl hr
  let W σ p := (fixedTwoCutChronologicalPaths b t (Equiv.refl _) σ p).2
  let G := chronologicalColdArmArray b u
  let A := canonicalLoopColdArmArray b T u
  let U p := reverseSubperiodProjectedArms b (canonicalLoopTerminalArmArray b t.val cut p)
  have hA : Measurable A := measurable_canonicalLoopColdArmArray b T u
  have hU : Measurable U := (measurable_reverseSubperiodProjectedArms b).comp
    (measurable_canonicalLoopTerminalArmArray b t.val cut)
  have hG : Measurable G := measurable_chronologicalColdArmArray b u
  have hCold (σ : Perm) (p : LoopPathSample b) : G (W σ p) = A (σ, p) := by
    funext j
    obtain ⟨i, d⟩ := j
    apply ContinuousMap.ext
    intro s
    funext k
    fin_cases d
    · change W σ p (false, i) (prefixTime u s) k = _
      rw [show W σ p (false, i) (prefixTime u s) k = _ from
        fixedTwoCutChronologicalPaths_refl_slot b t σ p false i (prefixTime u s) k]
      rfl
    · change W σ p (true, i) (reverseTime (prefixTime u s)) k = _
      rw [show W σ p (true, i) (reverseTime (prefixTime u s)) k = _ from
        fixedTwoCutChronologicalPaths_refl_slot b t σ p true i (reverseTime (prefixTime u s)) k]
      simp only [ite_true, reverseTime_reverse]
      rfl
  have hShift (σ : Perm) (p : LoopPathSample b) :
      G (wholePeriodHalfRerootPaths b σ (W σ p)) = U (σ, p) ∘ fun j ↦ (σ j.1, j.2) := by
    funext j
    obtain ⟨i, d⟩ := j
    apply ContinuousMap.ext
    intro s
    funext k
    have hClock : suffixTime cut (reverseTime s) = reverseTime (prefixTime u s) :=
      canonicalSubperiod_outwardClock T hl hr ht hrβ s
    fin_cases d
    · change wholePeriodHalfRerootPaths b σ (W σ p) (false, i) (prefixTime u s) k =
        loopBranchPath b t.val p.1 p.2.1 (suffixTime cut (reverseTime s)) (σ i)
      rw [wholePeriodHalfRerootPaths_apply, hClock]
      change W σ p (true, σ i) (prefixTime u s) k = _
      simpa only [ite_true] using
        fixedTwoCutChronologicalPaths_refl_slot b t σ p true (σ i) (prefixTime u s) k
    · change wholePeriodHalfRerootPaths b σ (W σ p) (true, i) (reverseTime (prefixTime u s)) k =
        loopBranchPath b t.val (p.1.1, relabelConfiguration b σ p.1.2) p.2.2
          (suffixTime cut (reverseTime s)) (σ.symm (σ i))
      rw [wholePeriodHalfRerootPaths_apply, hClock, Equiv.symm_apply_apply]
      change W σ p (false, i) (reverseTime (prefixTime u s)) k = _
      exact fixedTwoCutChronologicalPaths_refl_slot b t σ p false i (reverseTime (prefixTime u s)) k
  have hFixed (σ : Perm) :
      (∫⁻ p, f (U (σ, p)) ∂fixedPermutationLoopMeasure b v t.val σ) =
        ∫⁻ p, f (A (σ, p)) ∂fixedPermutationLoopMeasure b v t.val σ := by
    have h := lintegral_fixedTwoCutLoopMeasure_halfReroot b v t σ (hf.comp (hG.comp measurable_snd))
    rw [fixedTwoCutLoopMeasure_refl_first] at h
    change (∫⁻ p, f (G (wholePeriodHalfRerootPaths b σ (W σ p))) ∂fixedPermutationLoopMeasure b v t.val σ) =
      ∫⁻ p, f (G (W σ p)) ∂fixedPermutationLoopMeasure b v t.val σ at h
    simpa only [hShift, hCold, hNames] using h
  change (∫⁻ p, f (U p) ∂canonicalLoopMeasure b v T) = ∫⁻ p, f (A p) ∂canonicalLoopMeasure b v T
  simp only [canonicalLoopMeasure, permutationLoopMeasure, lintegral_smul_measure,
    lintegral_finsetSum_measure, smul_eq_mul]
  congr 2
  apply Finset.sum_congr rfl
  intro σ _
  have hTag : Measurable (fun p : LoopPathSample b ↦ (σ, p)) := measurable_const.prodMk measurable_id
  change (∫⁻ p, (f ∘ U) p ∂(fixedPermutationLoopMeasure b v t.val σ).map (fun p ↦ (σ, p))) =
    ∫⁻ p, (f ∘ A) p ∂(fixedPermutationLoopMeasure b v t.val σ).map (fun p ↦ (σ, p))
  rw [lintegral_map (hf.comp hU) hTag, lintegral_map (hf.comp hA) hTag]
  exact hFixed σ

/-- The original lifted law reads both jointly named short arms at the
cold origin in their outward orientation. -/
theorem lintegral_canonicalSubperiodLiftedMeasure_jointColdArms {l r : ℝ}
    (hl : 0 < l) (hr : 0 < r) (ht : l + r = T.val⁻¹ / 2) (hrβ : r < T.val⁻¹ / 2)
    {f : (Arm → Path) → ℝ≥0∞} (hf : Measurable f)
    (hNames : ∀ (ρ : Perm) (g : Arm → Path), f (g ∘ fun j ↦ (ρ j.1, j.2)) = f g) :
    (∫⁻ p : Lift, f (reverseSubperiodProjectedArms b (openArmProjectTaggedArmArray b.side r p.2))
      ∂canonicalSubperiodLiftedMeasure b v T l hr) =
      ∫⁻ p, f (canonicalLoopColdArmArray b T (canonicalColdArmClock T r hr hrβ) p)
        ∂canonicalLoopMeasure b v T := by
  refine (lintegral_canonicalSubperiodLiftedMeasure_jointProjectedArms b v T hl hr ht
    (hf.comp (measurable_reverseSubperiodProjectedArms b)) ?_).trans
    (lintegral_canonicalLoopMeasure_jointOutwardArms b v T hl hr ht hrβ hf hNames)
  intro ρ g
  exact hNames ρ (reverseSubperiodProjectedArms b g)

end
end BoseEinstein
