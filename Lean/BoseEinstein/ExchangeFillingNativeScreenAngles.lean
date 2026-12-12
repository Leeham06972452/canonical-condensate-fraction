import BoseEinstein.ExchangeFillingNativeCrossScreenWave
import BoseEinstein.ExchangeFillingNativeJointWave

/-! Smooth, equivariant screening angles on labelled native positions. -/

namespace BoseEinstein

open Set MeasureTheory
open scoped BigOperators
noncomputable section

local notation "smoothOrder" => ((⊤ : ℕ∞) : WithTop ℕ∞)

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {L M : SideLength} (o : Torus L) (p : Torus M)

/-- Smooth lifts on every species assignment imply measurability on the
native labelled input space. -/
theorem ExchangeFillingScreenAnglesSmooth.measurable
    {θ : ι → (ι → Torus L ⊕ Torus M) → ℝ}
    (hθ : ExchangeFillingScreenAnglesSmooth o p θ) (a : ι) : Measurable (θ a) := by
  let tag (x : ι → Torus L ⊕ Torus M) (i : ι) :=
    Sum.elim (fun _ ↦ false) (fun _ ↦ true) (x i)
  let z (x : ι → Torus L ⊕ Torus M) (i : ι) :=
    Sum.elim (localExchangeLift L o) (localExchangeLift M p) (x i)
  have hTag : Measurable tag := Measurable.of_eval
    fun i ↦ (measurable_const.sumElim measurable_const).comp (measurable_pi_apply i)
  have hZ : Measurable z := Measurable.of_eval fun i ↦
    (((measurePreserving_localExchangeLift L o).measurable).sumElim
      ((measurePreserving_localExchangeLift M p).measurable)).comp (measurable_pi_apply i)
  let f (x : ι → Torus L ⊕ Torus M) := ∑ s : ι → Bool,
    if tag x = s then θ a (fun i ↦ exchangeFillingInputProject o p (s i) (z x i)) else 0
  have hMeas : Measurable f := by
    apply Finset.measurable_sum
    intro s _
    exact Measurable.ite (hTag (measurableSet_singleton s)) ((hθ s a).continuous.measurable.comp hZ)
      measurable_const
  suffices hEq : f = θ a from hEq ▸ hMeas
  funext x
  have hx : (fun i ↦ exchangeFillingInputProject o p (tag x i) (z x i)) = x := by
    funext i
    cases hi : x i <;> simp [tag, z, hi, exchangeFillingInputProject]
  unfold f
  rw [Finset.sum_eq_single (tag x), ite_eq_left rfl, hx]
  · exact fun s _ hs ↦ ite_eq_right (Ne.symm hs)
  · exact fun h ↦ False.elim (h (Finset.mem_univ _))

/-- Pair-screening value for an auxiliary particle. Auxiliary-auxiliary
tests can be included when the auxiliary input is ideal. -/
def exchangeFillingNativePairScreen (ζ : (Fin 3 → ℝ) → ℝ) (r : ℝ) (screenAux : Bool)
    (y : Torus M) : Torus L ⊕ Torus M → ℝ
  | .inl x => exchangeFillingCrossTorusPairTest L M o p r ζ x y
  | .inr z => if screenAux then exchangeTorusPairTest M r (localExchangeAngle M p ζ) z y else 0

/-- Screen only auxiliary labels. The squared-test product combines all
the individual pair tests and omits the label being screened. -/
def exchangeFillingNativeScreenAngle (ζ : (Fin 3 → ℝ) → ℝ) (r : ℝ) (screenAux : Bool)
    (a : ι) (x : ι → Torus L ⊕ Torus M) : ℝ :=
  match x a with
  | .inl _ => 0
  | .inr y => exchangeScreenAngle Finset.univ
    (fun i ↦ if i = a then 0 else exchangeFillingNativePairScreen o p ζ r screenAux y (x i))

/-- Screening never discards a physical coordinate. -/
theorem exchangeFillingNativeScreenAngle_eq_zero_of_physical (ζ : (Fin 3 → ℝ) → ℝ)
    (r : ℝ) (screenAux : Bool) (x : ι → Torus L ⊕ Torus M) (a : ι)
    {u : Torus L} (hx : x a = Sum.inl u) :
    exchangeFillingNativeScreenAngle o p ζ r screenAux a x = 0 := by
  rw [exchangeFillingNativeScreenAngle, hx]

/-- A labelled permutation just reindexes the factors in the proximity
screen. -/
theorem exchangeFillingNativeScreenAngle_relabel (ζ : (Fin 3 → ℝ) → ℝ)
    (r : ℝ) (screenAux : Bool) (σ : Equiv.Perm ι) (x : ι → Torus L ⊕ Torus M) (a : ι) :
    exchangeFillingNativeScreenAngle o p ζ r screenAux a (x ∘ σ) =
      exchangeFillingNativeScreenAngle o p ζ r screenAux (σ a) x := by
  unfold exchangeFillingNativeScreenAngle
  change (match x (σ a) with
      | .inl _ => 0
      | .inr y => exchangeScreenAngle Finset.univ
        (fun i ↦ if i = a then 0 else exchangeFillingNativePairScreen o p ζ r screenAux y (x (σ i)))) =
    _
  cases x (σ a) with
  | inl _ => rfl
  | inr y =>
    dsimp only
    unfold exchangeScreenAngle
    congr 2
    apply Fintype.prod_equiv σ
    intro i
    dsimp only
    simp only [σ.injective.eq_iff]

omit [Fintype ι] [DecidableEq ι] in
private theorem contDiff_exchangeFillingAuxiliaryPairTest
    {H δ r : ℝ} (hδ : 0 < δ) (hM : H ≤ M.val) (hr : 0 < r) (hRad : 6 * r < M.val)
    {ζ : (Fin 3 → ℝ) → ℝ} (hζ : ContDiff ℝ smoothOrder ζ)
    (hsupp : Function.support ζ ⊆ localExchangeInset H δ) :
    ContDiff ℝ smoothOrder (fun xy : (Fin 3 → ℝ) × (Fin 3 → ℝ) ↦
      exchangeTorusPairTest M r (localExchangeAngle M p ζ) (localExchangeProject M p xy.1)
        (localExchangeProject M p xy.2)) := by
  have hz := contDiff_localExchangeAngle_project M p hδ hM hζ hsupp
  have hVac : ContDiff ℝ smoothOrder (fun z : (Fin 3 → ℝ) ↦
      torusVacancyCutoff M r 0 (localTorusPositionProject M z)) := by
    have h := Complex.reCLM.contDiff.comp (contDiff_torusVacancyCutoff_lift M hr hRad 0)
    change ContDiff ℝ smoothOrder (fun z : (Fin 3 → ℝ) ↦
      (torusVacancyCutoff M r 0 (localTorusPositionProject M z) : ℂ).re) at h
    simpa only [Complex.ofReal_re] using h
  simp_rw [exchangeTorusPairTest, localExchangeProject, add_sub_add_right_eq_sub,
    ← localTorusPositionProject_sub]
  exact (hz.comp contDiff_snd).mul (contDiff_const.sub (hVac.comp (contDiff_snd.sub contDiff_fst)))

set_option maxHeartbeats 850000 in
/-- The actual angle used in native screening has a smooth lift for
each assignment, including any auxiliary-auxiliary tests. -/
theorem exchangeFillingNativeScreenAngle_smooth
    {H δ r : ℝ} (hδ : 0 < δ) (hM : H ≤ M.val) (hr : 0 < r)
    (hL : 6 * r < L.val) (hRad : 6 * r < M.val)
    {ζ : (Fin 3 → ℝ) → ℝ} (hζ : ContDiff ℝ smoothOrder ζ)
    (hsupp : Function.support ζ ⊆ localExchangeInset H δ) (screenAux : Bool) :
    ExchangeFillingScreenAnglesSmooth o p (exchangeFillingNativeScreenAngle (ι := ι) o p ζ r screenAux) := by
  intro s a
  cases ha : s a with
  | false =>
    simp only [exchangeFillingNativeScreenAngle, ha, exchangeFillingInputProject]
    exact contDiff_const
  | true =>
    simp only [exchangeFillingNativeScreenAngle, ha, exchangeFillingInputProject]
    apply exchangeScreenAngle_contDiff
    intro i _
    by_cases hi : i = a
    · simp only [hi, ite_true]
      exact contDiff_const
    · simp only [hi, ite_false]
      have hAt : ContDiff ℝ smoothOrder (fun X : ι → Fin 3 → ℝ ↦ (X i, X a)) :=
        (contDiff_apply ℝ (Fin 3 → ℝ) i).prodMk (contDiff_apply ℝ (Fin 3 → ℝ) a)
      cases s i with
      | false =>
        simp only [exchangeFillingNativePairScreen]
        exact (contDiff_exchangeFillingCrossTorusPairTest L M o p hδ hM hr hL hζ hsupp).comp hAt
      | true =>
        cases screenAux
        · simp only [exchangeFillingNativePairScreen, Bool.false_eq_true, ite_false]
          exact contDiff_const
        · simp only [exchangeFillingNativePairScreen, ite_true]
          exact (contDiff_exchangeFillingAuxiliaryPairTest p hδ hM hr hRad hζ hsupp).comp hAt

/-- A distinct target whose native test is complete eliminates the
retained amplitude of the indicated auxiliary particle. -/
theorem cos_exchangeFillingNativeScreenAngle_eq_zero {ζ : (Fin 3 → ℝ) → ℝ} {r : ℝ}
    {screenAux : Bool} {x : ι → Torus L ⊕ Torus M} {a i : ι} {y : Torus M}
    (ha : x a = Sum.inr y) (hi : i ≠ a)
    (hComplete : exchangeFillingNativePairScreen o p ζ r screenAux y (x i) = 1) :
    Real.cos (exchangeFillingNativeScreenAngle o p ζ r screenAux a x) = 0 := by
  rw [exchangeFillingNativeScreenAngle, ha]
  exact exchangeScreenAngle_cos_eq_zero (Finset.mem_univ i) (by rw [ite_eq_right hi, hComplete])

end
end BoseEinstein
