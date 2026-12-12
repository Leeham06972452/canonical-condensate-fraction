import BoseEinstein.ClosedCycleInsertion

/-!
# The occupation test for a closed cycle

The occupation time is the sum of the two half-branch integrals in physical
time units. The single-cycle estimate isolates the weighted root marginal
that arises by changing the root to the time selected by this integral.
-/

namespace BoseEinstein

open MeasureTheory Set
open OAI.HardSphere OAI.HardSphere.Wiener
open scoped ENNReal

noncomputable section

/-- The time average of the indicator of `D` along one half-branch. -/
def branchProbeOccupation (b : Box) (D : Set (Torus b.side))
    (ω : ConfigurationPath b.particles b.side) (i : Fin b.particles) : ℝ :=
  ∫ s : Time, D.indicator (fun _ ↦ (1 : ℝ)) (ω s i)

theorem measurable_branchProbeOccupation (b : Box) {D : Set (Torus b.side)}
    (hD : MeasurableSet D) (i : Fin b.particles) :
    Measurable (fun ω ↦ branchProbeOccupation b D ω i) := by
  have hEval : Continuous (fun q : ConfigurationPath b.particles b.side × Time ↦ q.1 q.2 i) :=
    (continuous_apply i).comp (continuous_fst.eval continuous_snd)
  exact ((measurable_const.indicator hD).comp hEval.measurable).stronglyMeasurable.integral_prod_right'
    (ν := (volume : Measure Time)) |>.measurable

theorem branchProbeOccupation_nonneg (b : Box) (D : Set (Torus b.side))
    (ω : ConfigurationPath b.particles b.side) (i : Fin b.particles) :
    0 ≤ branchProbeOccupation b D ω i :=
  integral_nonneg (fun _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)

theorem ofReal_branchProbeOccupation (b : Box) {D : Set (Torus b.side)}
    (hD : MeasurableSet D) (ω : ConfigurationPath b.particles b.side) (i : Fin b.particles) :
    ENNReal.ofReal (branchProbeOccupation b D ω i) =
      ∫⁻ s : Time, D.indicator (fun _ ↦ (1 : ℝ≥0∞)) (ω s i) := by
  let G (s : Time) := D.indicator (fun _ ↦ (1 : ℝ)) (ω s i)
  have hG : Measurable G :=
    (measurable_const.indicator hD).comp ((continuous_apply i).comp ω.continuous).measurable
  have hBound (s : Time) : ‖G s‖ ≤ 1 := by
    by_cases h : ω s i ∈ D <;> simp [G, h]
  have hInt : Integrable G (volume : Measure Time) :=
    (integrable_const (1 : ℝ)).mono' hG.aestronglyMeasurable (.of_forall (by simpa using hBound))
  change ENNReal.ofReal (∫ s, G s) = _
  rw [ofReal_integral_eq_lintegral_ofReal hInt]
  · apply lintegral_congr
    intro s
    by_cases h : ω s i ∈ D <;> simp [G, h]
  · exact .of_forall (fun _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)

/-- The branch sampled before the midpoint, parametrized from the midpoint. -/
def firstOccupationBranch (b : Box) (t : ℝ) (p : LoopPathSample b) :
    ConfigurationPath b.particles b.side :=
  loopBranchPath b t p.1 p.2.1

/-- The branch sampled after the midpoint, with the permuted outer endpoint. -/
def secondOccupationBranch (b : Box) (t : ℝ)
    (σ : Equiv.Perm (Fin b.particles)) (p : LoopPathSample b) :
    ConfigurationPath b.particles b.side :=
  loopBranchPath b t (p.1.1, relabelConfiguration b σ p.1.2) p.2.2

theorem measurable_firstOccupationBranch (b : Box) (t : ℝ) :
    Measurable (firstOccupationBranch b t) := by
  let P := LoopPathSample b
  let E := LabelledEndpoints b
  let R := LoopBranch b
  have hE : Measurable (fun p : P ↦ p.1) := measurable_fst
  have hR : Measurable (fun p : P ↦ p.2.1) := measurable_fst.comp measurable_snd
  change Measurable ((fun q : E × R ↦ loopBranchPath b t q.1 q.2) ∘
    (fun p : P ↦ (p.1, p.2.1)))
  exact (measurable_loopBranchPath b t).comp (hE.prodMk hR)

theorem measurable_secondOccupationBranch (b : Box) (t : ℝ)
    (σ : Equiv.Perm (Fin b.particles)) : Measurable (secondOccupationBranch b t σ) := by
  let P := LoopPathSample b
  let E := LabelledEndpoints b
  let R := LoopBranch b
  have hX : Measurable (fun p : P ↦ p.1.1) := measurable_fst.comp measurable_fst
  have hY : Measurable (fun p : P ↦ p.1.2) := measurable_snd.comp measurable_fst
  have hσ : Measurable (fun p : P ↦ relabelConfiguration b σ p.1.2) :=
    (relabelConfiguration b σ).measurable.comp hY
  have hR : Measurable (fun p : P ↦ p.2.2) := measurable_snd.comp measurable_snd
  change Measurable ((fun q : E × R ↦ loopBranchPath b t q.1 q.2) ∘
    (fun p : P ↦ ((p.1.1, relabelConfiguration b σ p.1.2), p.2.2)))
  exact (measurable_loopBranchPath b t).comp ((hX.prodMk hσ).prodMk hR)

/-- The physical time spent in `D` by all labels in the closed path sample. -/
def shortCycleOccupationTime (b : Box) (t : ℝ) (σ : Equiv.Perm (Fin b.particles))
    (D : Set (Torus b.side)) (p : LoopPathSample b) : ℝ :=
  t * (∑ i, branchProbeOccupation b D (firstOccupationBranch b t p) i +
    ∑ i, branchProbeOccupation b D (secondOccupationBranch b t σ p) i)

theorem measurable_shortCycleOccupationTime (b : Box) (t : ℝ)
    (σ : Equiv.Perm (Fin b.particles)) {D : Set (Torus b.side)} (hD : MeasurableSet D) :
    Measurable (shortCycleOccupationTime b t σ D) := by
  unfold shortCycleOccupationTime
  exact ((Finset.measurable_sum _ (fun i _ ↦ (measurable_branchProbeOccupation b hD i).comp
    (measurable_firstOccupationBranch b t))).add
      (Finset.measurable_sum _ (fun i _ ↦ (measurable_branchProbeOccupation b hD i).comp
        (measurable_secondOccupationBranch b t σ)))).const_mul t

theorem shortCycleOccupationTime_nonneg (b : Box) {t : ℝ} (ht : 0 ≤ t)
    (σ : Equiv.Perm (Fin b.particles)) (D : Set (Torus b.side)) (p : LoopPathSample b) :
    0 ≤ shortCycleOccupationTime b t σ D p := by
  exact mul_nonneg ht (add_nonneg
    (Finset.sum_nonneg (fun i _ ↦ branchProbeOccupation_nonneg b D _ i))
    (Finset.sum_nonneg (fun i _ ↦ branchProbeOccupation_nonneg b D _ i)))

/-- The factor attached to a selected cycle in the exponential expansion. -/
def shortCycleOccupationExcess (b : Box) (t a : ℝ) (σ : Equiv.Perm (Fin b.particles))
    (D : Set (Torus b.side)) (p : LoopPathSample b) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (a * shortCycleOccupationTime b t σ D p) - 1)

theorem measurable_shortCycleOccupationExcess (b : Box) (t a : ℝ)
    (σ : Equiv.Perm (Fin b.particles)) {D : Set (Torus b.side)} (hD : MeasurableSet D) :
    Measurable (shortCycleOccupationExcess b t a σ D) :=
  (((measurable_shortCycleOccupationTime b t σ hD).const_mul a).exp.sub_const 1).ennreal_ofReal

theorem ofReal_exp_sub_one_le (y : ℝ) :
    ENNReal.ofReal (Real.exp y - 1) ≤ ENNReal.ofReal y * ENNReal.ofReal (Real.exp y) := by
  rw [← ENNReal.ofReal_mul' (Real.exp_nonneg y)]
  apply ENNReal.ofReal_le_ofReal
  have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-y)) (Real.exp_nonneg y)
  rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h
  nlinarith

private theorem lintegral_branchProbeOccupation_mul_le {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [SFinite μ] (b : Box) {D : Set (Torus b.side)} (hD : MeasurableSet D)
    {P : Ω → ConfigurationPath b.particles b.side} (hP : Measurable P)
    (i : Fin b.particles) {F : Ω → ℝ≥0∞} (hF : Measurable F) (M : ℝ≥0∞)
    (hMarginal : ∀ s : Time, (∫⁻ p, D.indicator (fun _ ↦ (1 : ℝ≥0∞)) (P p s i) * F p ∂μ) ≤ M) :
    (∫⁻ p, ENNReal.ofReal (branchProbeOccupation b D (P p) i) * F p ∂μ) ≤ M := by
  let G (q : Ω × Time) := D.indicator (fun _ ↦ (1 : ℝ≥0∞)) (P q.1 q.2 i) * F q.1
  have hEval : Continuous (fun q : ConfigurationPath b.particles b.side × Time ↦ q.1 q.2 i) :=
    (continuous_apply i).comp (continuous_fst.eval continuous_snd)
  have hD' : Measurable (D.indicator (fun _ ↦ (1 : ℝ≥0∞))) := measurable_const.indicator hD
  have hG : Measurable G :=
    (hD'.comp (hEval.measurable.comp ((hP.comp measurable_fst).prodMk measurable_snd))).mul
      (hF.comp measurable_fst)
  calc
    _ = ∫⁻ p, ∫⁻ s, G (p, s) ∂(volume : Measure Time) ∂μ := by
      apply lintegral_congr
      intro p
      rw [ofReal_branchProbeOccupation b hD]
      exact (lintegral_mul_const (F p)
        (hD'.comp ((continuous_apply i).comp (P p).continuous).measurable)).symm
    _ = ∫⁻ s : Time, ∫⁻ p, G (p, s) ∂μ := lintegral_lintegral_swap hG.aemeasurable
    _ ≤ ∫⁻ _ : Time, M := lintegral_mono hMarginal
    _ = M := by simp

/-- The uniform bound on the two weighted root marginals controls the
single-cycle insertion factor. The time factor counts both half-branches
of each label in the cycle. -/
theorem lintegral_shortCycleOccupationExcess_le (b : Box) {t a : ℝ} (ht : 0 ≤ t) (ha : 0 ≤ a)
    (σ : Equiv.Perm (Fin b.particles)) {D : Set (Torus b.side)} (hD : MeasurableSet D)
    (M : ℝ≥0∞) :
    let μ := freePermutationLoopMeasure b t σ
    let F := fun p ↦ ENNReal.ofReal (Real.exp (a * shortCycleOccupationTime b t σ D p))
    (∀ i (s : Time), (∫⁻ p,
      D.indicator (fun _ ↦ (1 : ℝ≥0∞)) (firstOccupationBranch b t p s i) * F p ∂μ) ≤ M) →
    (∀ i (s : Time), (∫⁻ p,
      D.indicator (fun _ ↦ (1 : ℝ≥0∞)) (secondOccupationBranch b t σ p s i) * F p ∂μ) ≤ M) →
    (∫⁻ p, shortCycleOccupationExcess b t a σ D p ∂μ) ≤
      ENNReal.ofReal (a * (2 * t * b.particles)) * M := by
  intro μ F hFirst hSecond
  have : SFinite (loopPathReference b) := sfinite_loopPathReference b
  have : SFinite μ := by unfold μ freePermutationLoopMeasure; infer_instance
  let A (i : Fin b.particles) (p : LoopPathSample b) :=
    ENNReal.ofReal (branchProbeOccupation b D (firstOccupationBranch b t p) i) * F p
  let B (i : Fin b.particles) (p : LoopPathSample b) :=
    ENNReal.ofReal (branchProbeOccupation b D (secondOccupationBranch b t σ p) i) * F p
  have hF : Measurable F :=
    ((measurable_shortCycleOccupationTime b t σ hD).const_mul a).exp.ennreal_ofReal
  have hA (i : Fin b.particles) : Measurable (A i) :=
    (((measurable_branchProbeOccupation b hD i).comp
      (measurable_firstOccupationBranch b t)).ennreal_ofReal).mul hF
  have hB (i : Fin b.particles) : Measurable (B i) :=
    (((measurable_branchProbeOccupation b hD i).comp
      (measurable_secondOccupationBranch b t σ)).ennreal_ofReal).mul hF
  have hAInt (i : Fin b.particles) : (∫⁻ p, A i p ∂μ) ≤ M :=
    lintegral_branchProbeOccupation_mul_le μ b hD (measurable_firstOccupationBranch b t)
      i hF M (hFirst i)
  have hBInt (i : Fin b.particles) : (∫⁻ p, B i p ∂μ) ≤ M :=
    lintegral_branchProbeOccupation_mul_le μ b hD (measurable_secondOccupationBranch b t σ)
      i hF M (hSecond i)
  calc
    _ ≤ ∫⁻ p, ENNReal.ofReal (a * shortCycleOccupationTime b t σ D p) * F p ∂μ :=
      lintegral_mono (fun p ↦ ofReal_exp_sub_one_le _)
    _ = ∫⁻ p, ENNReal.ofReal (a * t) * ((∑ i, A i p) + (∑ i, B i p)) ∂μ := by
      apply lintegral_congr
      intro p
      unfold shortCycleOccupationTime
      rw [← mul_assoc, ENNReal.ofReal_mul (mul_nonneg ha ht), mul_assoc,
        ENNReal.ofReal_add (Finset.sum_nonneg (fun i _ ↦ branchProbeOccupation_nonneg b D _ i))
          (Finset.sum_nonneg (fun i _ ↦ branchProbeOccupation_nonneg b D _ i)),
        ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ branchProbeOccupation_nonneg b D _ i),
        ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ branchProbeOccupation_nonneg b D _ i),
        add_mul, Finset.sum_mul, Finset.sum_mul]
    _ = ENNReal.ofReal (a * t) * ((∑ i, ∫⁻ p, A i p ∂μ) + (∑ i, ∫⁻ p, B i p ∂μ)) := by
      have hAs : Measurable (fun p ↦ ∑ i, A i p) := Finset.measurable_sum _ fun i _ ↦ hA i
      have hBs : Measurable (fun p ↦ ∑ i, B i p) := Finset.measurable_sum _ fun i _ ↦ hB i
      calc
        _ = ENNReal.ofReal (a * t) * (∫⁻ p, (∑ i, A i p) + (∑ i, B i p) ∂μ) :=
          lintegral_const_mul _ (hAs.add hBs)
        _ = _ := by
          congr 1
          calc
            _ = (∫⁻ p, (∑ i, A i p) ∂μ) + (∫⁻ p, (∑ i, B i p) ∂μ) :=
              lintegral_add_left hAs _
            _ = _ := by
              congr 1
              · exact lintegral_finsetSum _ (fun i _ ↦ hA i)
              · exact lintegral_finsetSum _ (fun i _ ↦ hB i)
    _ ≤ ENNReal.ofReal (a * t) * ((b.particles : ℝ≥0∞) * M + (b.particles : ℝ≥0∞) * M) := by
      gcongr
      · simpa [nsmul_eq_mul] using Finset.sum_le_sum (s := Finset.univ) (fun i _ ↦ hAInt i)
      · simpa [nsmul_eq_mul] using Finset.sum_le_sum (s := Finset.univ) (fun i _ ↦ hBInt i)
    _ = _ := by
      have hk : ENNReal.ofReal (b.particles : ℝ) = (b.particles : ℝ≥0∞) := by simp
      rw [← add_mul, ← mul_assoc, ← hk, ← ENNReal.ofReal_add (by positivity) (by positivity),
        ← ENNReal.ofReal_mul (mul_nonneg ha ht)]
      congr 2
      ring

/-- Dividing by the cyclic multiplicity leaves one physical period. -/
theorem lintegral_shortCycleOccupationExcess_unrooted_le (b : Box) {t a : ℝ}
    (ht : 0 ≤ t) (ha : 0 ≤ a) (σ : Equiv.Perm (Fin b.particles)) (hk : 0 < b.particles)
    {D : Set (Torus b.side)} (hD : MeasurableSet D) (M : ℝ≥0∞) :
    let μ := freePermutationLoopMeasure b t σ
    let F := fun p ↦ ENNReal.ofReal (Real.exp (a * shortCycleOccupationTime b t σ D p))
    (∀ i (s : Time), (∫⁻ p,
      D.indicator (fun _ ↦ (1 : ℝ≥0∞)) (firstOccupationBranch b t p s i) * F p ∂μ) ≤ M) →
    (∀ i (s : Time), (∫⁻ p,
      D.indicator (fun _ ↦ (1 : ℝ≥0∞)) (secondOccupationBranch b t σ p s i) * F p ∂μ) ≤ M) →
    (b.particles : ℝ≥0∞)⁻¹ * (∫⁻ p, shortCycleOccupationExcess b t a σ D p ∂μ) ≤
      ENNReal.ofReal (a * (2 * t)) * M := by
  intro μ F hFirst hSecond
  have h := lintegral_shortCycleOccupationExcess_le b ht ha σ hD M hFirst hSecond
  have hb : (b.particles : ℝ≥0∞)⁻¹ * (∫⁻ p, shortCycleOccupationExcess b t a σ D p ∂μ) ≤
      (b.particles : ℝ≥0∞)⁻¹ * (ENNReal.ofReal (a * (2 * t * b.particles)) * M) := by
    gcongr
  refine hb.trans_eq ?_
  have he : a * (2 * t * b.particles) = (b.particles : ℝ) * (a * (2 * t)) := by ring
  rw [he, ENNReal.ofReal_mul (by positivity : 0 ≤ (b.particles : ℝ)),
    ENNReal.ofReal_natCast, ← mul_assoc, ← mul_assoc,
    ENNReal.inv_mul_cancel (by exact_mod_cast hk.ne') (ENNReal.natCast_ne_top _), one_mul]

end
end BoseEinstein
