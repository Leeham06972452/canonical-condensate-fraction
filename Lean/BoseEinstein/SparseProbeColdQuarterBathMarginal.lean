import BoseEinstein.SparseProbeQuarterSubperiodSuffixLaw
import BoseEinstein.SparseProbeWarmBathPhaseAlignment

/-! An exact one-label bath readout of the normalized cold branch sum. -/

namespace BoseEinstein

open MeasureTheory ProbabilityTheory Set MarkedSegment OAI.HardSphere OAI.HardSphere.Wiener
open OpenArmFreezeContext
open scoped Classical ENNReal

noncomputable section

/-- A bin on the local incoming-arm clock starts at the corresponding
suffix phase of its canonical half, with the same remaining-time fraction. -/
def sparseProbeColdQuarterBathWindow (L : SideLength) (s d : Time)
    (p : ConfigurationPath 1 L) : ConfigurationPath 1 L :=
  configurationPrefix 1 L d (configurationSuffix 1 L s p)

theorem measurable_sparseProbeColdQuarterBathWindow (L : SideLength) (s d : Time) :
    Measurable (sparseProbeColdQuarterBathWindow L s d) :=
  (configurationPrefix_continuous 1 L d).measurable.comp (configurationSuffix_continuous 1 L s).measurable

theorem sparseProbeColdQuarterBathWindow_apply (L : SideLength) (s d : Time)
    (p : ConfigurationPath 1 L) (u : Time) (j : Fin 1) :
    sparseProbeColdQuarterBathWindow L s d p u j = p (suffixTime s (prefixTime d u)) j := rfl

theorem sparseProbeColdQuarter_nestedSuffixTime (a s u : Time) :
    suffixTime a (suffixTime s u) = suffixTime (suffixTime a s) u := by
  apply Subtype.ext
  change (a : ℝ) + (1 - (a : ℝ)) * ((s : ℝ) + (1 - (s : ℝ)) * (u : ℝ)) =
    ((a : ℝ) + (1 - (a : ℝ)) * (s : ℝ)) +
      (1 - ((a : ℝ) + (1 - (a : ℝ)) * (s : ℝ))) * (u : ℝ)
  ring

theorem sparseProbeColdQuarterBathWindow_mesh (L : SideLength) {n : ℕ} (j : Fin n)
    (p : ConfigurationPath 1 L) :
    sparseProbeColdQuarterBathWindow L (sparseProbePhaseMeshTime n j.castSucc)
      (sparseProbePhaseMeshBathSuffix j) p =
    p.comp (sparseProbeBridgeBinTime (sparseProbePhaseMeshTime n j.castSucc)
      (sparseProbePhaseMeshTime n j.succ) (sparseProbePhaseMeshTime_le j)) := by
  apply ContinuousMap.ext
  intro u
  funext k
  rw [sparseProbeColdQuarterBathWindow_apply, sparseProbePhaseMeshBathSuffix_apply]
  rfl

theorem sparseProbeColdQuarterBathWindow_prefix (L : SideLength) (d : Time)
    (p : ConfigurationPath 1 L) :
    sparseProbeColdQuarterBathWindow L 0 d p = configurationPrefix 1 L d p := by
  apply ContinuousMap.ext
  intro u
  funext k
  rw [sparseProbeColdQuarterBathWindow_apply]
  have hz (q : Time) : suffixTime 0 q = q := by
    apply Subtype.ext
    change (0 : ℝ) + (1 - 0) * (q : ℝ) = (q : ℝ)
    ring
  rw [hz]
  rfl

theorem sparseProbeColdQuarterBathWindow_duration (T : Temperature) {l t : ℝ}
    (hl : 0 < l) (ht : 0 < t) (hClock : l + t = T.val⁻¹ / 2) (s d : Time) :
    sparseProbeBathBinDuration T (suffixTime (subperiodCutTime l t hl ht) s) d =
      t * (1 - (s : ℝ)) * (d : ℝ) := by
  have hStart := (subperiodCutTime_physical hl ht s).2
  unfold sparseProbeBathBinDuration
  rw [← hClock, mul_sub, mul_one, hStart]
  ring

theorem sparseProbeColdQuarterBathWindow_start_lt_one {l t : ℝ}
    (hl : 0 < l) (ht : 0 < t) (s : Time) (hs : (s : ℝ) < 1) :
    (suffixTime (subperiodCutTime l t hl ht) s : ℝ) < 1 := by
  let a := subperiodCutTime l t hl ht
  change (a : ℝ) + (1 - (a : ℝ)) * (s : ℝ) < 1
  have h := mul_pos (sub_pos.mpr (subperiodCutTime_lt_one hl ht)) (sub_pos.mpr hs)
  linarith only [h]

set_option maxHeartbeats 2200000 in
/-- Every measurable one-path bath test on a local incoming-arm window
reads exactly its intensity in the same normalized tilted physical law. -/
theorem lintegral_sparseProbeColdQuarterBathWindow_eq_intensity
    (b : Box) (v : Interaction) (T : Temperature) (hZ : 0 < interactionPartitionFunction b v T)
    {l t : ℝ} (hl : 0 < l) (ht : 0 < t) (hClock : l + t = T.val⁻¹ / 2)
    {w : Torus b.side → ℝ} (hw : Measurable w) {C : ℝ} (hC : ∀ x, |w x| ≤ C)
    (side : Fin 2) (s d : Time) {f : ConfigurationPath 1 b.side → ℝ≥0∞} (hf : Measurable f) :
    let a := subperiodCutTime l t hl ht
    let Z := canonicalStaticFieldLoopMeasure b v T w (-1) univ
    let c := ENNReal.ofReal ((b.particles.factorial : ℝ)⁻¹)
    (Z⁻¹ * c ^ 2) * ∑ τ : Equiv.Perm (Fin b.particles), ∑ σ : Equiv.Perm (Fin b.particles),
      ∫⁻ p, (∑ j : Fin b.particles, f (sparseProbeColdQuarterBathWindow b.side s d
        (onePathAt j (sparseProbeQuarterSubperiodIncomingPath b t side p))))
        ∂staticProbeSubperiodLiftedBranch b v l ht τ σ w =
    ∫⁻ γ, f γ ∂sparseProbeBathIntensity b v T w 1 (side = 1) (suffixTime a s) d := by
  intro a Z c
  let g := f ∘ sparseProbeColdQuarterBathWindow b.side s d
  have hg : Measurable g := hf.comp (measurable_sparseProbeColdQuarterBathWindow b.side s d)
  let F (ω : ConfigurationPath b.particles b.side) := ∑ j, g (onePathAt j ω)
  have hF : Measurable F := Finset.measurable_fun_sum _ fun j _ ↦ hg.comp (onePathAt_continuous j).measurable
  have hSym (π : Equiv.Perm (Fin b.particles)) (ω : ConfigurationPath b.particles b.side) :
      F (relabelPath b π ω) = F ω := by
    have hP (j : Fin b.particles) : onePathAt j (relabelPath b π ω) = onePathAt (π j) ω := by
      apply ContinuousMap.ext
      intro u
      funext k
      rw [show onePathAt j (relabelPath b π ω) u k = (relabelPath b π ω) u j from rfl,
        relabelPath_apply, relabelConfiguration_apply]
      rfl
    unfold F
    simp_rw [hP]
    exact Equiv.sum_comp π (fun j ↦ g (onePathAt j ω))
  change (Z⁻¹ * c ^ 2) * (∑ τ, ∑ σ, ∫⁻ p,
    F (sparseProbeQuarterSubperiodIncomingPath b t side p) ∂staticProbeSubperiodLiftedBranch b v l ht τ σ w) = _
  rw [lintegral_staticProbeQuarterSubperiodIncomingPath_eq_suffix b v T hZ hl ht hClock hw hC side hF hSym,
    lintegral_sparseProbeBathIntensity b v T w 1 (side = 1) (suffixTime a s) d hf, one_mul]
  apply lintegral_congr
  intro p
  simp only [F, g, Function.comp_apply]
  apply Finset.sum_congr rfl
  intro j _
  congr 1
  apply ContinuousMap.ext
  intro u
  funext k
  rw [sparseProbeColdQuarterBathWindow_apply]
  change canonicalLoopHalfPath b T (side = 1) p (suffixTime a (suffixTime s (prefixTime d u))) j =
    canonicalLoopHalfPath b T (side = 1) p (suffixTime (suffixTime a s) (prefixTime d u)) j
  rw [sparseProbeColdQuarter_nestedSuffixTime]

end
end BoseEinstein
