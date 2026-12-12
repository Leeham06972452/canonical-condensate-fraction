import BoseEinstein.CanonicalExchangeCollarGeometry
import BoseEinstein.LocalExchangeInteractionScreening
import BoseEinstein.LocalExchangeScreeningTorus
import BoseEinstein.LocalExchangeOutputMarginalPosition
import BoseEinstein.ConfinementGeometry

/-!
# The bounded pair interaction in the filling exchange

The two output interactions use their own torus periodizations. A transferred
pair has the original pair cost when its rotation coefficient is nonzero.
Potentially interacting mixed pairs give a completed proximity test.
-/

namespace BoseEinstein

open Filter MeasureTheory Set
open scoped ENNReal

noncomputable section

/-- The two pair costs in a shared physical chart. Auxiliary points use their
Cartesian chart coordinates in the receiving torus. -/
def exchangeFillingPairPotential (L M : SideLength) (o : Torus L) (p : Torus M)
    (w : BoundedRepulsion) (b : Bool) (x y : Torus L) : ℝ :=
  if b then w.periodize M (localExchangeTransport L M o p x - localExchangeTransport L M o p y)
  else w.periodize L (x - y)

theorem exchangeFillingPairPotential_nonneg (L M : SideLength) (o : Torus L)
    (p : Torus M) (w : BoundedRepulsion) (b : Bool) (x y : Torus L) :
    0 ≤ exchangeFillingPairPotential L M o p w b x y := by
  cases b <;> exact w.periodize_nonneg _ _

theorem exchangeFillingPairPotential_comm (L M : SideLength) (o : Torus L)
    (p : Torus M) (w : BoundedRepulsion) (b : Bool) (x y : Torus L) :
    exchangeFillingPairPotential L M o p w b x y =
      exchangeFillingPairPotential L M o p w b y x := by
  unfold exchangeFillingPairPotential
  cases b <;> simp only [Bool.false_eq_true, ↓reduceIte]
  · rw [← neg_sub, w.periodize_neg]
  · rw [← neg_sub, w.periodize_neg]

private theorem exchangeFilling_mixed_angles {a d : ℝ} {out : Bool}
    (h : localExchangeCoefficient a out false * localExchangeCoefficient d out true ≠ 0) :
    ¬ (a = 0 ∧ d = 0) ∧ ¬ (a = Real.pi / 2 ∧ d = Real.pi / 2) := by
  cases out <;> constructor <;> rintro ⟨ha, hd⟩ <;>
    exact h (by simp [ha, hd, localExchangeCoefficient])

private theorem exchangeFilling_sourceAngle_ne_zero {a : ℝ} {out input : Bool}
    (hne : out ≠ input) (h : localExchangeCoefficient a out input ≠ 0) : a ≠ 0 := by
  intro ha
  cases out <;> cases input <;> simp_all [localExchangeCoefficient]

private theorem exchangeFilling_mixed_distance_le (L M : SideLength)
    (o : Torus L) (p : Torus M) (w : BoundedRepulsion) {H K : ℝ}
    (hK : 0 < K) (hL : H ≤ L.val) (hM : H ≤ M.val) (hRange : w.range ≤ K / 2)
    {x y : Torus L} (hy : y ∈ localExchangeCell L o H) {b : Bool}
    (hv : exchangeFillingPairPotential L M o p w b x y ≠ 0)
    (hc : localExchangeCoefficient
      (localExchangeAngle L o (canonicalExchangeRotationAngle H K (3 * K)) x) b false *
      localExchangeCoefficient
        (localExchangeAngle L o (canonicalExchangeRotationAngle H K (3 * K)) y) b true ≠ 0) :
    torusDistance L x y ≤ w.range := by
  cases b
  · exact le_of_not_gt (fun h ↦ hv
      (boundedRepulsion_periodize_eq_zero_of_range_lt L w x y h))
  · let T := localExchangeTransport L M o p
    have hClose : torusDistance M (T x) (T y) ≤ w.range :=
      le_of_not_gt (fun h ↦ hv
        (boundedRepulsion_periodize_eq_zero_of_range_lt M w (T x) (T y) h))
    have hθ : localExchangeAngle L o (canonicalExchangeRotationAngle H K (3 * K)) x ≠ 0 :=
      exchangeFilling_sourceAngle_ne_zero (by decide : true ≠ false)
        (fun h ↦ hc (by rw [h, zero_mul]))
    have hx : localExchangeLift L o x ∈ localExchangeInset H K :=
      support_canonicalExchangeRotationAngle_subset (by linarith : K < 3 * K) hθ
    exact (localExchangeTransport_torusDistance_le_iff L M o p hL hM
      (by linarith : w.range < K) hx hy).mp hClose

/-- A mixed physical–auxiliary pair with a nonzero output interaction and
transition coefficient activates the auxiliary particle's screening test. -/
theorem exchangeFilling_mixed_pair_test_eq_one (L M : SideLength)
    (o : Torus L) (p : Torus M) (w : BoundedRepulsion) {H K r : ℝ}
    (hK : 0 < K) (hL : H ≤ L.val) (hM : H ≤ M.val) (hRange : w.range ≤ K / 2)
    (hr : 0 < r) (hrRange : w.range ≤ 2 * r)
    {x y : Torus L} (hy : y ∈ localExchangeCell L o H) {b : Bool}
    (hv : exchangeFillingPairPotential L M o p w b x y ≠ 0)
    (hc : localExchangeCoefficient
      (localExchangeAngle L o (canonicalExchangeRotationAngle H K (3 * K)) x) b false *
      localExchangeCoefficient
        (localExchangeAngle L o (canonicalExchangeRotationAngle H K (3 * K)) y) b true ≠ 0) :
    exchangeTorusPairTest L r (localExchangeAngle L o (canonicalExchangeLowerScreen H K))
      x y = 1 := by
  have hClose := exchangeFilling_mixed_distance_le L M o p w hK hL hM hRange hy hv hc
  have hz := canonicalExchangeLowerScreen_eq_one_of_mixed_torus L o hK hL hRange
    hClose (exchangeFilling_mixed_angles hc)
  apply exchangeTorusPairTest_eq_one L hr _ hz
  rw [torusDistance_comm L y x]
  exact hClose.trans hrRange

/-- A same-input pair transferred with nonzero amplitude has identical
pair cost on the two tori. -/
theorem exchangeFilling_pairPotential_eq_of_transfer (L M : SideLength)
    (o : Torus L) (p : Torus M) (w : BoundedRepulsion) {H K : ℝ}
    (hK : 0 < K) (hL : H ≤ L.val) (hM : H ≤ M.val) (hr : w.range < K)
    {x y : Torus L} {b a : Bool} (hne : b ≠ a)
    (hc : localExchangeCoefficient
      (localExchangeAngle L o (canonicalExchangeRotationAngle H K (3 * K)) x) b a *
      localExchangeCoefficient
        (localExchangeAngle L o (canonicalExchangeRotationAngle H K (3 * K)) y) b a ≠ 0) :
    exchangeFillingPairPotential L M o p w b x y =
      exchangeFillingPairPotential L M o p w a x y := by
  have hx := exchangeFilling_sourceAngle_ne_zero hne (fun h ↦ hc (by rw [h, zero_mul]))
  have hy := exchangeFilling_sourceAngle_ne_zero
    (a := localExchangeAngle L o (canonicalExchangeRotationAngle H K (3 * K)) y) hne
    (fun h ↦ hc (by rw [h, mul_zero]))
  have hab : K < 3 * K := by linarith
  have hx' : localExchangeLift L o x ∈ localExchangeInset H K :=
    support_canonicalExchangeRotationAngle_subset hab hx
  have hy' : y ∈ localExchangeCell L o H :=
    localExchangeInset_subset hK (support_canonicalExchangeRotationAngle_subset hab hy)
  have h := localExchangeTransport_periodize_eq L M o p w hL hM hr hx' hy'
  cases a <;> cases b <;> simp_all [exchangeFillingPairPotential]

private theorem exchangeFilling_pairBudget (L M : SideLength)
    (o : Torus L) (p : Torus M) (w : BoundedRepulsion) {H K : ℝ}
    (hK : 0 < K) (hL : H ≤ L.val) (hM : H ≤ M.val) (hr : w.range < K)
    (x y : Torus L) (a : Bool) :
    (∑ b : Bool, exchangeFillingPairPotential L M o p w b x y *
      (localExchangeCoefficient
        (localExchangeAngle L o (canonicalExchangeRotationAngle H K (3 * K)) x) b a *
      localExchangeCoefficient
        (localExchangeAngle L o (canonicalExchangeRotationAngle H K (3 * K)) y) b a) ^ 2) ≤
      exchangeFillingPairPotential L M o p w a x y := by
  let θ := localExchangeAngle L o (canonicalExchangeRotationAngle H K (3 * K))
  let v (b : Bool) := exchangeFillingPairPotential L M o p w b x y
  let c (b : Bool) := localExchangeCoefficient (θ x) b a * localExchangeCoefficient (θ y) b a
  change (∑ b, v b * c b ^ 2) ≤ v a
  have hEq (b : Bool) : v b * c b ^ 2 = v a * c b ^ 2 := by
    by_cases he : b = a
    · rw [he]
    by_cases hz : c b = 0
    · simp [hz]
    rw [show v b = v a from exchangeFilling_pairPotential_eq_of_transfer L M o p w
      hK hL hM hr he hz]
  simp_rw [hEq, ← Finset.mul_sum]
  exact (mul_le_mul_of_nonneg_left
    (sum_localExchange_sameOutput_probability_le (θ x) (θ y) a a)
    (exchangeFillingPairPotential_nonneg L M o p w a x y)).trans_eq (mul_one _)

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Only auxiliary labels are tested, and every physical label is a target. -/
def exchangeFillingScreenTargets (s : ι → Bool) (a : ι) : Finset ι :=
  if s a then Finset.univ.filter (fun k ↦ s k = false) else ∅

variable [LinearOrder ι]

/-- Only pairs of living labels appear in the interacting marginals. -/
def exchangeFillingLivingPairPotential (v : Bool → ι → ι → ℝ)
    (d : ι → Bool) (b : Bool) (i j : ι) : ℝ :=
  if d i = false ∧ d j = false then v b i j else 0

private theorem sum_exchangeFilling_routed_input_interaction_le
    {κ : Type*} (v : Bool → ι → ι → ℝ) (hv : ∀ b i j, 0 ≤ v b i j)
    (ψ : (ι → Bool) → ℂ) (targets : (ι → Bool) → ι → Finset κ) (q : (ι → Bool) → ι → κ → ℝ) :
    (∑ d : ι → Bool, localExchangeInteractionEnergy
      (exchangeFillingLivingPairPotential v d)
      (localExchangeRoutedAmplitude ψ targets q (fun _ ↦ d))) ≤
    localExchangeInteractionEnergy v ψ := by
  simp_rw [localExchangeInteractionEnergy_eq_sum_assignments]
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro s _
  let U := ∑ i, ∑ j ∈ Finset.univ.filter (fun j ↦ i < j),
    if s i = s j then v (s i) i j else 0
  let A := fun d ↦ exchangeScreenAssignmentAmplitude
    (fun a ↦ exchangeScreenAngle (targets s a) (q s a)) d
  calc
    _ ≤ ∑ d : ι → Bool, A d ^ 2 * (U * ‖ψ s‖ ^ 2) := by
      apply Finset.sum_le_sum
      intro d _
      simp only [localExchangeRoutedAmplitude, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        mul_pow, sq_abs]
      rw [mul_left_comm]
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      apply Finset.sum_le_sum
      intro i _
      apply Finset.sum_le_sum
      intro j _
      by_cases hs : s i = s j
      · rw [ite_eq_left hs, ite_eq_left hs]
        by_cases hd : d i = false ∧ d j = false
        · simp [exchangeFillingLivingPairPotential, hd]
        · simpa [exchangeFillingLivingPairPotential, hd] using hv (s i) i j
      · simp [hs]
    _ = _ := by rw [← Finset.sum_mul, sum_exchangeScreenAssignmentAmplitude_sq, one_mul]

set_option maxHeartbeats 750000 in
/-- The total interaction across all discarded assignments is bounded by
the full input pair interaction. The discarded output itself is ideal. -/
theorem exchangeFilling_boundedInteraction_screen_rotate_le (L M : SideLength)
    (o : Torus L) (p : Torus M) (w : BoundedRepulsion) {H K r : ℝ}
    (hK : 0 < K) (hL : H ≤ L.val) (hM : H ≤ M.val) (hRange : w.range ≤ K / 2)
    (hr : 0 < r) (hrRange : w.range ≤ 2 * r)
    (X : ι → Torus L) (ψ : (ι → Bool) → ℂ) (n : ℕ)
    (hNumber : ∀ s, ψ s ≠ 0 → localExchangePhysicalCount s = n)
    (hAuxChart : ∀ s, ψ s ≠ 0 → ∀ i, s i = true → X i ∈ localExchangeCell L o H) :
    (∑ d : ι → Bool, localExchangeInteractionEnergy
      (exchangeFillingLivingPairPotential (fun b i j ↦ exchangeFillingPairPotential L M o p w b (X i) (X j)) d)
      (localExchangeAmplitude (fun i ↦ if d i then 0 else
        localExchangeAngle L o (canonicalExchangeRotationAngle H K (3 * K)) (X i))
        (localExchangeRoutedAmplitude ψ exchangeFillingScreenTargets
          (fun _ a k ↦ exchangeTorusPairTest L r
            (localExchangeAngle L o (canonicalExchangeLowerScreen H K)) (X k) (X a))
          (fun _ ↦ d)))) ≤
    localExchangeInteractionEnergy (fun b i j ↦ exchangeFillingPairPotential L M o p w b (X i) (X j)) ψ := by
  let θ := localExchangeAngle L o (canonicalExchangeRotationAngle H K (3 * K)) ∘ X
  let v (b : Bool) (i j : ι) := exchangeFillingPairPotential L M o p w b (X i) (X j)
  let q (_ : ι → Bool) (a k : ι) :=
    exchangeTorusPairTest L r (localExchangeAngle L o (canonicalExchangeLowerScreen H K)) (X k) (X a)
  let F (d : ι → Bool) := localExchangeRoutedAmplitude ψ exchangeFillingScreenTargets q (fun _ ↦ d)
  have hOrig (d s : ι → Bool) (hF : F d s ≠ 0) : ψ s ≠ 0 := by
    intro hz
    exact hF (by simp [F, localExchangeRoutedAmplitude, hz])
  refine le_trans (Finset.sum_le_sum fun d _ ↦ ?_)
    (sum_exchangeFilling_routed_input_interaction_le v
      (fun b i j ↦ exchangeFillingPairPotential_nonneg L M o p w b (X i) (X j))
      ψ exchangeFillingScreenTargets q)
  let θd (i : ι) := if d i then 0 else θ i
  let vd := exchangeFillingLivingPairPotential v d
  refine localExchangeInteractionEnergy_rotate_le θd (F d) vd vd n
    (fun s hF ↦ hNumber s (hOrig d s hF)) ?_ ?_
  · intro i j _ b hv s hne hF
    have hD : d i = false ∧ d j = false := by
      by_contra h
      exact hv (by simp [vd, exchangeFillingLivingPairPotential, h])
    have hV : v b i j ≠ 0 := by simpa [vd, exchangeFillingLivingPairPotential, hD] using hv
    simp only [θd, hD.1, hD.2, Bool.false_eq_true, ite_false]
    by_contra hc
    have hKill (a k : ι) (ha : s a = true) (hk : s k = false) (hda : d a = false)
        (hV : v b k a ≠ 0) (hCoeff : localExchangeCoefficient (θ k) b (s k) *
          localExchangeCoefficient (θ a) b (s a) ≠ 0) : F d s = 0 := by
      apply localExchangeRoutedAmplitude_eq_zero _ _ _ _ s a k hda
      · simp [exchangeFillingScreenTargets, ha, hk]
      · exact exchangeFilling_mixed_pair_test_eq_one L M o p w hK hL hM hRange hr hrRange
          (hAuxChart s (hOrig d s hF) a ha) hV (by rwa [← hk, ← ha])
    apply hF
    cases hi : s i <;> cases hj : s j
    · exact (hne (hi.trans hj.symm)).elim
    · exact hKill j i hj hi hD.2 hV hc
    · exact hKill i j hi hj hD.1
        (by simpa only [v, exchangeFillingPairPotential_comm L M o p w b (X i) (X j)] using hV)
        (by rwa [mul_comm])
    · exact (hne (hi.trans hj.symm)).elim
  · intro i j _ s hs _
    by_cases hD : d i = false ∧ d j = false
    · rw [← hs]
      simpa only [vd, exchangeFillingLivingPairPotential, ite_eq_left hD, θd, hD.1, hD.2,
        Bool.false_eq_true, ite_false, true_and, ite_true, θ, Function.comp_apply, v] using
        exchangeFilling_pairBudget L M o p w hK hL hM (by linarith) (X i) (X j) (s i)
    · simp [vd, exchangeFillingLivingPairPotential, hD]

/-- The bounded pair energy of a sector marginal is the corresponding
pair-energy integral of its joint wave. -/
theorem localExchangeOutputMarginal_pairInteraction {Y I J : Type*} [MeasurableSpace Y]
    [Countable I] [Countable J] {ν : Measure Y} [IsFiniteMeasure ν]
    (b : Box) (v : Interaction) (A : HilbertBasis I ℂ (ConfigurationL2 b))
    (B : HilbertBasis J ℂ (Lp ℂ 2 ν))
    (f : Lp ℂ 2 ((volume : Measure (Configuration b)).prod ν)) :
    (localExchangeOutputMarginal B f (pairInteractionOperator b v)).re =
      ∫ z : Configuration b × Y, v.pairEnergy b z.1 * ‖f z‖ ^ 2 ∂volume.prod ν := by
  obtain ⟨M, _, hM⟩ := v.pairEnergy_bounded b
  have hLp : MemLp (fun X ↦ (v.pairEnergy b X : ℂ)) ∞ (volume : Measure (Configuration b)) := by
    apply memLp_top_of_bound
      (Complex.continuous_ofReal.measurable.comp (v.measurable_pairEnergy b)).aestronglyMeasurable M
    exact Eventually.of_forall fun X ↦ by
      simpa only [Function.comp_apply, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (v.pairEnergy_nonneg b X)]
        using hM X
  have hOp : pairInteractionOperator b v = boundedRealMultiplication (v.pairEnergy b) hLp := by
    apply ContinuousLinearMap.ext
    intro u
    apply Lp.ext
    exact (pairInteractionOperator_ae_eq b v u).trans
      (boundedRealMultiplication_ae _ hLp u).symm
  rw [hOp]
  exact localExchangeOutputMarginal_position A B f (v.measurable_pairEnergy b) hLp
    (v.pairEnergy_nonneg b) hM

end
end BoseEinstein
