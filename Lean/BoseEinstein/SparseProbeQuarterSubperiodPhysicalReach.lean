import BoseEinstein.SparseProbeQuarterSubperiodSuffixLaw

/-! Charge rejected coarse roots to the two physical suffix displacement counts. -/

namespace BoseEinstein

open MeasureTheory ProbabilityTheory Set GoodSiteRouting OAI.HardSphere OAI.HardSphere.Wiener OpenArmFreezeContext
open scoped Classical ENNReal

noncomputable section

local notation "Frozen" root => (Finset.univ.erase root)
private abbrev ReachPath (L : SideLength) := ConfigurationPath 1 L

/-- A physical suffix whose mark lies in the source and whose actual
torus displacement exceeds the reach. -/
def sparseProbeQuarterSubperiodFarStep (L : SideLength) (A : Set (Torus L)) (reach : ℝ) :
    Set (ReachPath L) := {ω | ω 1 0 ∈ A ∧ reach < torusDistance L (ω 1 0) (ω 0 0)}

theorem measurableSet_sparseProbeQuarterSubperiodFarStep (L : SideLength)
    {A : Set (Torus L)} (hA : MeasurableSet A) (reach : ℝ) :
    MeasurableSet (sparseProbeQuarterSubperiodFarStep L A reach) := by
  have hPin (d : Time) : Measurable (fun ω : ReachPath L ↦ ω d 0) :=
    (measurable_pi_apply 0).comp (continuous_eval_const d).measurable
  exact (hA.preimage (hPin 1)).inter
    (measurableSet_lt measurable_const ((continuous_torusDistance L).measurable.comp ((hPin 1).prodMk (hPin 0))))

set_option maxHeartbeats 2400000 in
/-- The normalized two-arm reach loss on balanced coarse sources is at
most the sum of the actual one-path suffix counts on both physical sides. -/
theorem quarterRetainedRootMean_reachRejected_le_suffixIntensity
    (b : Box) (v : Interaction) (T : Temperature) (hZ : 0 < interactionPartitionFunction b v T)
    {l t cutoff : ℝ} (hl : 0 < l) (ht : 0 < t) (hClock : l + t = T.val⁻¹ / 2)
    {m : ℕ} (S : Finset (Child m)) {I : Type*} [Fintype I]
    (home : Child m → I) (D : I → Set (Torus b.side)) (hD : ∀ i, MeasurableSet (D i))
    (hDisj : Pairwise (fun i j ↦ Disjoint (D i) (D j))) (copies : ℕ)
    (hCopies : ∀ j, (S.filter (fun i ↦ home i = j)).card = copies)
    {w : Torus b.side → ℝ} (hw : Measurable w) {C : ℝ} (hC : ∀ x, |w x| ≤ C) :
    let a := subperiodCutTime l t hl ht
    let A := ⋃ i, D i
    let reach := cutoff * Real.sqrt t
    let far := sparseProbeQuarterSubperiodFarStep b.side A reach
    quarterRetainedRootMean b v T l ht S w
      (fun τ σ root i ↦ (quarterSubperiodAnchorReach b τ σ root reach)ᶜ.indicator
        (staticProbeRootProbeIndicator b root (D (home i)))) (fun _ _ _ _ _ ↦ 1) ≤
      (copies : ℝ≥0∞) * ∑ d : Fin 2, sparseProbeBathIntensity b v T w 1 (d = 1) a 1 far := by
  intro a A reach far
  let f : ReachPath b.side → ℝ≥0∞ := far.indicator (fun _ ↦ 1)
  let F (ω : ConfigurationPath b.particles b.side) := ∑ j, f (onePathAt j ω)
  have hFar : MeasurableSet far := measurableSet_sparseProbeQuarterSubperiodFarStep b.side
    (MeasurableSet.iUnion hD) reach
  have hf : Measurable f := measurable_const.indicator hFar
  have hF : Measurable F := Finset.measurable_fun_sum _ fun j _ ↦ hf.comp (onePathAt_continuous j).measurable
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
    exact Equiv.sum_comp π (fun j ↦ f (onePathAt j ω))
  let branch (τ σ) := staticProbeSubperiodLiftedBranch b v l ht τ σ w
  let reject (τ σ) (root : Fin b.particles) (i : Child m) (p : CanonicalSubperiodArmArray b) :=
    (quarterSubperiodAnchorReach b τ σ root reach)ᶜ.indicator
      (staticProbeRootProbeIndicator b root (D (home i))) (splitTiltedSubperiodArms b (Frozen root) p)
  have hReject (τ σ root i) : Measurable (reject τ σ root i) :=
    ((measurable_staticProbeRootProbeIndicator b root (hD (home i))).indicator
      (measurableSet_quarterSubperiodAnchorReach b τ σ root reach).compl).comp
        (splitTiltedSubperiodArms b (Frozen root)).measurable
  have hBranch (τ σ) : (∑ root, ∑ i ∈ S, ∫⁻ p, reject τ σ root i p ∂branch τ σ) ≤
      (copies : ℝ≥0∞) * ∑ d : Fin 2, ∫⁻ p, F (sparseProbeQuarterSubperiodIncomingPath b t d p) ∂branch τ σ := by
    have hSum (root : Fin b.particles) : (∑ i ∈ S, ∫⁻ p, reject τ σ root i p ∂branch τ σ) =
        ∫⁻ p, ∑ i ∈ S, reject τ σ root i p ∂branch τ σ :=
      (lintegral_finsetSum S (fun i _ ↦ hReject τ σ root i)).symm
    simp_rw [hSum]
    have hRead (d : Fin 2) : Measurable (fun p ↦ F (sparseProbeQuarterSubperiodIncomingPath b t d p)) :=
      hF.comp (measurable_sparseProbeQuarterSubperiodIncomingPath b t d)
    rw [← lintegral_finsetSum _ (fun root _ ↦ Finset.measurable_fun_sum _ (fun i _ ↦ hReject τ σ root i)),
      ← lintegral_finsetSum _ (fun d _ ↦ hRead d),
      ← lintegral_const_mul' _ _ (ENNReal.natCast_ne_top copies)]
    apply lintegral_mono_ae
    filter_upwards [sparseProbeQuarterSubperiodIncomingPath_pins_ae b v l ht τ σ w] with p hp
    simp only [F]
    rw [Finset.sum_comm (s := Finset.univ) (t := (Finset.univ : Finset (Fin b.particles)))]
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j _
    let z := splitTiltedSubperiodArms b (Frozen j) p
    let reachGate := quarterSubperiodAnchorReach b τ σ j reach
    by_cases hReach : z ∈ reachGate
    · have hZero (i : Child m) : reject τ σ j i p = 0 :=
        indicator_of_notMem (show z ∉ reachGateᶜ from fun h ↦ h hReach) _
      simp only [hZero, Finset.sum_const_zero, zero_le]
    · by_cases hHome : p.1.1.2 j ∈ A
      · have hRaw : ¬ ∀ d, torusDistance b.side (p.1.1.2 j)
            (staticProbeRootAnchor b τ σ j (p.1.1.1, p.1.2) d) ≤ reach := hReach
        obtain ⟨d, hd⟩ := not_forall.mp hRaw
        have hPath : onePathAt j (sparseProbeQuarterSubperiodIncomingPath b t d p) ∈ far := by
          change sparseProbeQuarterSubperiodIncomingPath b t d p 1 j ∈ A ∧
            reach < torusDistance b.side (sparseProbeQuarterSubperiodIncomingPath b t d p 1 j)
              (sparseProbeQuarterSubperiodIncomingPath b t d p 0 j)
          rw [(hp j d).1, (hp j d).2]
          exact ⟨hHome, lt_of_not_ge hd⟩
        have hOne : 1 ≤ ∑ e : Fin 2, f (onePathAt j (sparseProbeQuarterSubperiodIncomingPath b t e p)) := by
          rw [← show f (onePathAt j (sparseProbeQuarterSubperiodIncomingPath b t d p)) = 1 from indicator_of_mem hPath _]
          exact Finset.single_le_sum (f := fun e : Fin 2 ↦ f (onePathAt j (sparseProbeQuarterSubperiodIncomingPath b t e p)))
            (fun _ _ ↦ zero_le) (Finset.mem_univ d)
        calc
          _ ≤ ∑ i ∈ S, (D (home i)).indicator (fun _ ↦ (1 : ℝ≥0∞)) (p.1.1.2 j) := by
            apply Finset.sum_le_sum
            intro i _
            refine (indicator_le_self' (fun _ _ ↦ zero_le) _).trans_eq ?_
            exact staticProbeRootProbeIndicator_split b j (D (home i)) p
          _ ≤ (copies : ℝ≥0∞) := sum_quarterCoarseSourceIndicator_le_copies S home D hDisj copies hCopies _
          _ ≤ _ := (mul_le_mul' le_rfl hOne).trans_eq' (by rw [mul_one])
      · have hZero (i : Child m) : reject τ σ j i p = 0 := by
          have hNot : p.1.1.2 j ∉ D (home i) := fun hx ↦ hHome (mem_iUnion.mpr ⟨home i, hx⟩)
          change (reachGateᶜ.indicator (staticProbeRootProbeIndicator b j (D (home i)))) z = 0
          rw [indicator_of_mem (show z ∈ reachGateᶜ from hReach),
            staticProbeRootProbeIndicator_split b j (D (home i)) p, indicator_of_notMem hNot]
        simp only [hZero, Finset.sum_const_zero, zero_le]
  have hMean (d : Fin 2) : ((canonicalStaticFieldLoopMeasure b v T w (-1) univ)⁻¹ *
      ENNReal.ofReal ((b.particles.factorial : ℝ)⁻¹) ^ 2) * ∑ τ, ∑ σ,
        ∫⁻ p, F (sparseProbeQuarterSubperiodIncomingPath b t d p) ∂branch τ σ =
        sparseProbeBathIntensity b v T w 1 (d = 1) a 1 far := by
    rw [lintegral_staticProbeQuarterSubperiodIncomingPath_eq_suffix b v T hZ hl ht hClock hw hC d hF hSym,
      ← lintegral_indicator_one hFar]
    change _ = ∫⁻ γ, f γ ∂sparseProbeBathIntensity b v T w 1 (d = 1) a 1
    rw [lintegral_sparseProbeBathIntensity b v T w 1 (d = 1) a 1 hf, one_mul]
    apply lintegral_congr
    intro p
    change (∑ j, f (onePathAt j _)) = ∑ j, f (sparseProbeBathBin b T (d = 1) a 1 j p)
    congr 1
    funext j
    congr 1
    apply ContinuousMap.ext
    intro u
    funext k
    unfold sparseProbeBathBin
    have hu : prefixTime (1 : Time) u = u := by apply Subtype.ext; change 1 * (u : ℝ) = _; ring
    change canonicalLoopHalfPath b T (d = 1) p (suffixTime a u) j =
      canonicalLoopHalfPath b T (d = 1) p (suffixTime a (prefixTime 1 u)) j
    rw [hu]
  unfold quarterRetainedRootMean
  simp only [one_mul]
  change _ * (∑ τ, ∑ σ, ∑ root, ∑ i ∈ S, ∫⁻ p, reject τ σ root i p ∂branch τ σ) ≤ _
  refine (mul_le_mul' le_rfl (Finset.sum_le_sum fun τ _ ↦ Finset.sum_le_sum fun σ _ ↦ hBranch τ σ)).trans_eq ?_
  let N := (canonicalStaticFieldLoopMeasure b v T w (-1) univ)⁻¹ *
    ENNReal.ofReal ((b.particles.factorial : ℝ)⁻¹) ^ 2
  let B τ σ d := ∫⁻ p, F (sparseProbeQuarterSubperiodIncomingPath b t d p) ∂branch τ σ
  change N * (∑ τ, ∑ σ, (copies : ℝ≥0∞) * ∑ d, B τ σ d) = _
  simp only [Fin.sum_univ_two, ← Finset.mul_sum, Finset.sum_add_distrib, mul_left_comm N, mul_add N]
  rw [hMean 0, hMean 1]
  rfl

end
end BoseEinstein
