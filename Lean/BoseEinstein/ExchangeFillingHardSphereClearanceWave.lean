import BoseEinstein.ExchangeFillingBoundedInteractionWave
import BoseEinstein.HardSphereStepComparison
import BoseEinstein.ScatteringTrialPeriodicProfile
import BoseEinstein.SmoothCutoff

/-! Hard-sphere clearance follows from the bounded step comparison. -/

namespace BoseEinstein

noncomputable section

/-- Pair distance on the selected receiving torus in the common coordinates. -/
def exchangeFillingPairDistance (L M : SideLength) (o : Torus L) (p : Torus M)
    (b : Bool) (x y : Torus L) : ℝ :=
  if b then torusDistance M (localExchangeTransport L M o p x) (localExchangeTransport L M o p y)
  else torusDistance L x y

private theorem exchangeTorusDistance_sub_zero (L : SideLength) (x y : Torus L) :
    torusDistance L (x - y) 0 = torusDistance L x y := by
  simp only [torusDistance, Pi.sub_apply, Pi.zero_apply, dist_eq_norm, sub_zero]

private theorem exchangeStepPeriodize (L : SideLength) {R : ℝ} (hR : 0 < R)
    (hFit : R < L.val / 2) (x y : Torus L) :
    (boundedStepRepulsion R 1 hR one_pos).periodize L (x - y) =
      if torusDistance L x y < R then 1 else 0 := by
  let w := boundedStepRepulsion R 1 hR one_pos
  rw [w.periodize_eq_radial_torusDistance L hFit,
    torusDistance_zero_eq_norm_centeredPosition, w.radialValue_norm]
  change (if ‖centeredPosition L (x - y)‖ < R then 1 else 0) = _
  rw [← torusDistance_zero_eq_norm_centeredPosition, exchangeTorusDistance_sub_zero]

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [LinearOrder ι]

set_option maxHeartbeats 1300000 in
/-- The screened and rotated wave vanishes in every living assignment
with an output pair closer than the clearance of the two input waves. -/
theorem exchangeFilling_lowerHardSphereAmplitude_zero (L M : SideLength)
    (o : Torus L) (p : Torus M) {H K r R : ℝ} (hK : 0 < K) (hr : 0 < r) (hR : 0 < R)
    (hL : H ≤ L.val) (hM : H ≤ M.val) (hSmall : R ≤ K / 2) (hRange : R ≤ 2 * r)
    (hFitL : R < L.val / 2) (hFitM : R < M.val / 2)
    (X : ι → Torus L) (ψ : (ι → Bool) → ℂ) (n : ℕ)
    (hNumber : ∀ s, ψ s ≠ 0 → localExchangePhysicalCount s = n)
    (hAuxChart : ∀ s, ψ s ≠ 0 → ∀ i, s i = true → X i ∈ localExchangeCell L o H)
    (hClear : ∀ s, ψ s ≠ 0 → ∀ i j, i < j → s i = s j →
      R ≤ exchangeFillingPairDistance L M o p (s i) (X i) (X j))
    (discard out : ι → Bool) {i j : ι} (hij : i < j)
    (hdi : discard i = false) (hdj : discard j = false)
    (hSame : out i = out j)
    (hClose : exchangeFillingPairDistance L M o p (out i) (X i) (X j) < R) :
    localExchangeAmplitude (fun k ↦ if discard k then 0 else
      localExchangeAngle L o (canonicalExchangeRotationAngle H K (3 * K)) (X k))
      (localExchangeRoutedAmplitude ψ exchangeFillingScreenTargets
        (fun _ a k ↦ exchangeTorusPairTest L r
          (localExchangeAngle L o (canonicalExchangeLowerScreen H K)) (X k) (X a))
        (fun _ ↦ discard)) out = 0 := by
  let w := boundedStepRepulsion R 1 hR one_pos
  let v (b : Bool) (i j : ι) := exchangeFillingPairPotential L M o p w b (X i) (X j)
  let vd (d : ι → Bool) := exchangeFillingLivingPairPotential v d
  let U (d : ι → Bool) := localExchangeAmplitude (fun k ↦ if d k then 0 else
    localExchangeAngle L o (canonicalExchangeRotationAngle H K (3 * K)) (X k))
    (localExchangeRoutedAmplitude ψ exchangeFillingScreenTargets
      (fun _ a k ↦ exchangeTorusPairTest L r
        (localExchangeAngle L o (canonicalExchangeLowerScreen H K)) (X k) (X a))
      (fun _ ↦ d))
  have hV (b : Bool) (i j : ι) : v b i j =
      if exchangeFillingPairDistance L M o p b (X i) (X j) < R then 1 else 0 := by
    cases b
    · exact exchangeStepPeriodize L hR hFitL _ _
    · exact exchangeStepPeriodize M hR hFitM _ _
  have hIn : localExchangeInteractionEnergy v ψ = 0 := by
    rw [localExchangeInteractionEnergy_eq_sum_assignments]
    apply Finset.sum_eq_zero
    intro s _
    by_cases hs : ψ s = 0
    · simp [hs]
    suffices (∑ i, ∑ j ∈ Finset.univ.filter (fun j ↦ i < j),
        if s i = s j then v (s i) i j else 0) = 0 by rw [this, zero_mul]
    apply Finset.sum_eq_zero
    intro k _
    apply Finset.sum_eq_zero
    intro l hl
    by_cases hkl : s k = s l
    · rw [ite_eq_left hkl, hV, ite_eq_right (not_lt.mpr (hClear s hs k l (Finset.mem_filter.mp hl).2 hkl))]
    · simp [hkl]
  have hOut : (∑ d, localExchangeInteractionEnergy (vd d) (U d)) ≤ 0 :=
    (exchangeFilling_boundedInteraction_screen_rotate_le L M o p w hK hL hM hSmall hr hRange
      X ψ n hNumber hAuxChart).trans_eq hIn
  let W (d s : ι → Bool) (k l : ι) := if s k = s l then vd d (s k) k l else 0
  let A (d s : ι → Bool) := ∑ k, ∑ l ∈ Finset.univ.filter (fun l ↦ k < l), W d s k l
  have hW (d s : ι → Bool) (k l : ι) : 0 ≤ W d s k l := by
    unfold W
    split
    · unfold vd exchangeFillingLivingPairPotential
      split
      · exact exchangeFillingPairPotential_nonneg L M o p w _ _ _
      · exact le_rfl
    · exact le_rfl
  have hA (d s : ι → Bool) : 0 ≤ A d s :=
    Finset.sum_nonneg (fun k _ ↦ Finset.sum_nonneg (fun l _ ↦ hW d s k l))
  have hEnergy (d : ι → Bool) :
      localExchangeInteractionEnergy (vd d) (U d) = ∑ s, A d s * ‖U d s‖ ^ 2 :=
    localExchangeInteractionEnergy_eq_sum_assignments _ _
  have hPair : W discard out i j = 1 := by
    change (if out i = out j then exchangeFillingLivingPairPotential v discard (out i) i j else 0) = 1
    rw [ite_eq_left hSame, exchangeFillingLivingPairPotential, ite_eq_left ⟨hdi, hdj⟩, hV,
      ite_eq_left hClose]
  have hA₁ : 1 ≤ A discard out := by
    rw [← hPair]
    exact (Finset.single_le_sum (fun l _ ↦ hW discard out i l)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hij⟩)).trans
      (Finset.single_le_sum (f := fun k ↦ ∑ l ∈ Finset.univ.filter (fun l ↦ k < l), W discard out k l)
        (fun k _ ↦ Finset.sum_nonneg (fun l _ ↦ hW discard out k l)) (Finset.mem_univ i))
  simp_rw [hEnergy] at hOut
  have hOne := mul_le_mul_of_nonneg_right hA₁ (sq_nonneg ‖U discard out‖)
  have hNonneg (d s : ι → Bool) : 0 ≤ A d s * ‖U d s‖ ^ 2 := mul_nonneg (hA d s) (sq_nonneg _)
  have hTerm := (Finset.single_le_sum (fun s _ ↦ hNonneg discard s) (Finset.mem_univ out)).trans
    (Finset.single_le_sum (fun d _ ↦ Finset.sum_nonneg (fun s _ ↦ hNonneg d s)) (Finset.mem_univ discard))
  have hZero : ‖U discard out‖ ^ 2 ≤ 0 := by
    simpa only [one_mul] using hOne.trans (hTerm.trans hOut)
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hZero (sq_nonneg _)))

private theorem exchangeFilling_support_distance {Ω : Type*} [TopologicalSpace Ω]
    (F : Ω → ℂ) (d : Ω → ℝ) (hd : Continuous d) {R : ℝ}
    (hClear : ∀ Y, d Y < R → F Y = 0) {X : Ω} (hX : X ∈ tsupport F) : R ≤ d X := by
  have hSub : Function.support F ⊆ d ⁻¹' Set.Ici R := by
    intro Y hY
    exact le_of_not_gt fun h ↦ hY (hClear Y h)
  have hDist : X ∈ d ⁻¹' Set.Ici R := closure_minimal hSub (isClosed_Ici.preimage hd) hX
  exact hDist

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 900000 in
private theorem exchangeFillingHardSphere_tsupport (b : Box) {a R : ℝ} (hMargin : a < R)
    (F : Configuration b → ℂ)
    (hClear : ∀ (X : Configuration b) (i j : Fin b.particles), i < j →
      torusDistance b.side (X i) (X j) < R → F X = 0) :
    tsupport F ⊆ hardSphereDomain b a := by
  intro X hX
  refine (mem_hardSphereDomain b a X).2 ?_
  intro i j hij
  let d (Y : Configuration b) := torusDistance b.side (Y i) (Y j)
  have hi : Continuous (fun Y : Configuration b ↦ Y i) :=
    continuous_apply (A := fun _ : Fin b.particles ↦ Torus b.side) i
  have hj : Continuous (fun Y : Configuration b ↦ Y j) :=
    continuous_apply (A := fun _ : Fin b.particles ↦ Torus b.side) j
  have hPair : Continuous (fun Y : Configuration b ↦ (Y i, Y j)) :=
    hi.prodMk hj
  have hDistContinuous : Continuous (fun z : Torus b.side × Torus b.side ↦
      torusDistance b.side z.1 z.2) := continuous_torusDistance b.side
  have hd : Continuous d := by
    change Continuous ((fun z : Torus b.side × Torus b.side ↦ torusDistance b.side z.1 z.2) ∘
      (fun Y : Configuration b ↦ (Y i, Y j)))
    exact hDistContinuous.comp hPair
  have hDist : R ≤ d X := exchangeFilling_support_distance F d hd (fun Y h ↦ hClear Y i j hij h) hX
  change a < d X
  exact hMargin.trans_le hDist

/-- A positive pair-clearance margin puts a smooth output slice in the
physical hard-sphere core. The derivative integrability follows from
smoothness on the periodic configuration space. -/
def exchangeFillingHardSphereSmoothSlice (b : Box) (a : {a : ℝ // 0 < a})
    {R : ℝ} (hMargin : a.val < R) (F : Configuration b → ℂ)
    (hSmooth : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun X : LiftedConfiguration b ↦ F (projectConfiguration b X)))
    (hClear : ∀ (X : Configuration b) (i j : Fin b.particles), i < j →
      torusDistance b.side (X i) (X j) < R → F X = 0) :
    SmoothTest b (.hardSphere a) :=
  SmoothTest.ofContDiff b (.hardSphere a) F hSmooth (exchangeFillingHardSphere_tsupport b hMargin F hClear)

end
end BoseEinstein
