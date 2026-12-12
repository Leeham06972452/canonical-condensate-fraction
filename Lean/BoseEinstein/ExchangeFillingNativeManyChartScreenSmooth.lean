import BoseEinstein.ExchangeFillingNativeManyChartRotationSmooth
import BoseEinstein.ExchangeFillingNativeManyChartWeightBound

/-! Joint smoothness of the canonical screening and complete simultaneous exchange. -/
namespace BoseEinstein
namespace ExchangeFillingNativeChartFamily

open Set
open scoped BigOperators Classical
noncomputable section

open private contDiff_exchangeFillingAuxiliaryPairTest from BoseEinstein.ExchangeFillingNativeScreenAngles
open private taggedProject from BoseEinstein.ExchangeFillingNativeManyChartWeightBound
open private project_translate_origin from BoseEinstein.ExchangeFillingNativeManyChartRotationSmooth

variable {C I : Type*} [Fintype C] [DecidableEq C] [Fintype I] [DecidableEq I] {L M : SideLength}
variable (F : ExchangeFillingNativeChartFamily C L M)
local notation "S" => Option (C × Bool)
local notation "Point" => ExchangeFillingManyChartPoint C L M
local notation "Input" => ExchangeFillingManyChartInputPoint C L M
local notation "Coord" => Fin 3 → ℝ
local notation "smoothOrder" => ((⊤ : ℕ∞) : WithTop ℕ∞)

/-- Smoothness on the unflagged original native input tori, allowing every origin. -/
def InputBranchSmooth {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (U : (I → Input) → E) : Prop :=
  ∀ (s : I → Option C) (o : I → Torus L) (p : I → Torus M),
    ContDiff ℝ smoothOrder (fun X : I → Coord ↦ U (fun i ↦ taggedProject (o i) (p i) (s i) (X i)))

omit [Fintype C] [DecidableEq C] [DecidableEq I] in
private theorem inputBranchSmooth_of_cover {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {U : (I → Input) → E}
    (h : ∀ s : I → Option C, ∃ o : Torus L, ∃ p : Torus M,
      ContDiff ℝ smoothOrder (fun X : I → Coord ↦ U (fun i ↦ taggedProject o p (s i) (X i)))) :
    InputBranchSmooth U := by
  intro s o p
  obtain ⟨o₀, p₀, hU⟩ := h s
  let a (i : I) := if s i = none then localExchangeLift L o₀ (o i) else localExchangeLift M p₀ (p i)
  have hT : ContDiff ℝ smoothOrder (fun X : I → Coord ↦ X + a) := contDiff_id.add contDiff_const
  convert hU.comp hT using 1
  funext X
  apply congrArg U
  funext i
  cases hs : s i with
  | none =>
    simp only [hs, taggedProject, Pi.add_apply, a]
    exact congrArg Sum.inl (project_translate_origin L (o i) o₀ (X i))
  | some c =>
    simp only [hs, taggedProject, Pi.add_apply, a, Option.some_ne_none, ite_false]
    exact congrArg (fun x ↦ Sum.inr (c, x)) (project_translate_origin M (p i) p₀ (X i))

set_option maxHeartbeats 850000 in
omit [Fintype C] in
/-- The exact upper screening angle is jointly smooth on each fixed input tag. -/
theorem inputBranchSmooth_upperScreenAngle {K r : ℝ} (hK : 0 < K) (hF : F.IsCanonicalUpper K)
    (hr : 0 < r) (hrL : 6 * r < L.val) (hrM : 6 * r < M.val) (b : I) :
    InputBranchSmooth (F.upperScreenAngle K r b) := by
  apply inputBranchSmooth_of_cover
  intro s
  rcases hb : s b with _ | c
  · exact ⟨0, 0, by simp only [upperScreenAngle, hb, taggedProject]; exact contDiff_const⟩
  · refine ⟨F.physicalOrigin c, F.auxiliaryOrigin c, ?_⟩
    simp only [upperScreenAngle, hb, taggedProject]
    apply exchangeScreenAngle_contDiff
    intro i _
    by_cases hi : i = b
    · simp only [hi, ite_true]
      exact contDiff_const
    · simp only [hi, ite_false]
      have hFit : 5 * K ≤ M.val := (hF.1 c) ▸ F.auxiliaryFits c
      have hSupp := support_canonicalExchangeInsetCutoff_subset (H := 5 * K) (by linarith : K / 8 < K / 4)
      have hζ := contDiff_canonicalExchangeInsetCutoff (5 * K) (K / 8) (K / 4)
      have hArg : ContDiff ℝ smoothOrder (fun Z : I → Coord ↦ (Z i, Z b)) :=
        (contDiff_apply ℝ Coord i).prodMk (contDiff_apply ℝ Coord b)
      rcases hs : s i with _ | d
      · change ContDiff ℝ smoothOrder (fun Z : I → Coord ↦ exchangeFillingCrossTorusPairTest L M
          (F.physicalOrigin c) (F.auxiliaryOrigin c) r (canonicalExchangeInsetCutoff (5 * K) (K / 8) (K / 4))
          (localExchangeProject L (F.physicalOrigin c) (Z i)) (localExchangeProject M (F.auxiliaryOrigin c) (Z b)))
        have hCross := contDiff_exchangeFillingCrossTorusPairTest L M (F.physicalOrigin c) (F.auxiliaryOrigin c)
          (H := 5 * K) (δ := K / 8) (r := r) (ζ := canonicalExchangeInsetCutoff (5 * K) (K / 8) (K / 4))
          (by positivity : 0 < K / 8) hFit hr hrL hζ hSupp
        have hComp := hCross.comp hArg
        convert hComp using 1
        rfl
      · by_cases hd : d = c
        · subst d
          simp only [upperPairScreen, ite_true]
          have hPair := contDiff_exchangeFillingAuxiliaryPairTest (F.auxiliaryOrigin c) (by positivity : 0 < K / 8)
            hFit hr hrM hζ hSupp
          have hComp := hPair.comp hArg
          convert hComp using 1
          rfl
        · simp only [upperPairScreen, hd, ite_false]
          exact contDiff_const

set_option maxHeartbeats 850000 in
omit [Fintype C] [DecidableEq C] in
/-- The exact lower screening angle is jointly smooth on each fixed input tag. -/
theorem inputBranchSmooth_lowerScreenAngle {H K r : ℝ} (hK : 0 < K) (hF : F.IsCanonicalLower H K)
    (hr : 0 < r) (hrL : 6 * r < L.val) (b : I) : InputBranchSmooth (F.lowerScreenAngle H K r b) := by
  apply inputBranchSmooth_of_cover
  intro s
  rcases hb : s b with _ | c
  · exact ⟨0, 0, by simp only [lowerScreenAngle, hb, taggedProject]; exact contDiff_const⟩
  · refine ⟨F.physicalOrigin c, F.auxiliaryOrigin c, ?_⟩
    simp only [lowerScreenAngle, hb, taggedProject]
    apply exchangeScreenAngle_contDiff
    intro i _
    by_cases hi : i = b
    · simp only [hi, ite_true]
      exact contDiff_const
    · simp only [hi, ite_false]
      have hFit : H ≤ M.val := (hF.1 c) ▸ F.auxiliaryFits c
      have hArg : ContDiff ℝ smoothOrder (fun Z : I → Coord ↦ (Z i, Z b)) :=
        (contDiff_apply ℝ Coord i).prodMk (contDiff_apply ℝ Coord b)
      rcases hs : s i with _ | d
      · change ContDiff ℝ smoothOrder (fun Z : I → Coord ↦ exchangeFillingCrossTorusPairTest L M
          (F.physicalOrigin c) (F.auxiliaryOrigin c) r (canonicalExchangeLowerScreen H K)
          (localExchangeProject L (F.physicalOrigin c) (Z i)) (localExchangeProject M (F.auxiliaryOrigin c) (Z b)))
        have hCross := contDiff_exchangeFillingCrossTorusPairTest L M (F.physicalOrigin c) (F.auxiliaryOrigin c)
          (H := H) (δ := K / 4) (r := r) (ζ := canonicalExchangeLowerScreen H K)
          (by positivity : 0 < K / 4) hFit hr hrL (contDiff_canonicalExchangeLowerScreen H K)
          (fun _ hz ↦ (support_canonicalExchangeLowerScreen_subset hK hz).1)
        have hComp := hCross.comp hArg
        convert hComp using 1
        rfl
      · exact contDiff_const

omit [Fintype C] [DecidableEq C] [DecidableEq I] in
/-- The smooth screening amplitude multiplies the same unflagged original wave in each output branch. -/
theorem outputBranchSmooth_routingValue (θ : I → (I → Input) → ℝ) (hθ : ∀ i, InputBranchSmooth (θ i))
    (U : (I → Input) → ℂ) (hU : InputBranchSmooth U) : OutputBranchSmooth (routingValue θ U) := by
  intro s o p
  let t (i : I) := (s i).map Prod.fst
  let d (i : I) := if let some (_, b) := s i then b else false
  let Z (X : I → Coord) (i : I) := taggedProject (o i) (p i) (t i) (X i)
  have hF (X : I → Coord) (i : I) : forgetRoute (outputTaggedProject (o i) (p i) (s i) (X i)) = Z X i := by
    rcases h : s i with _ | ⟨c, b⟩ <;> simp [h, Z, t, outputTaggedProject, taggedProject, forgetRoute]
  have hD (X : I → Coord) (i : I) : readRoute (outputTaggedProject (o i) (p i) (s i) (X i)) = d i := by
    rcases h : s i with _ | ⟨c, b⟩ <;> simp [h, d, outputTaggedProject, readRoute]
  have hAmplitude : ContDiff ℝ smoothOrder (fun X : I → Coord ↦
      exchangeScreenAssignmentAmplitude (fun i ↦ θ i (Z X)) d) := by
    unfold exchangeScreenAssignmentAmplitude
    apply contDiff_prod
    intro i _
    cases d i with
    | false =>
      simp only [Bool.false_eq_true, ite_false]
      exact Real.contDiff_cos.comp (hθ i t o p)
    | true =>
      simp only [ite_true]
      exact Real.contDiff_sin.comp (hθ i t o p)
  have h := (Complex.ofRealCLM.contDiff.comp hAmplitude).mul (hU t o p)
  convert h using 1
  funext X
  unfold routingValue
  simp_rw [hF X, hD X]
  rfl

/-- The full native two-stage exchange preserves the true branchwise smooth output class. -/
theorem outputBranchSmooth_jointValue {m : ℕ}
    (θ : Fin (m + 1) → (Fin (m + 1) → Input) → ℝ) (hθ : ∀ i, InputBranchSmooth (θ i))
    (U : (Fin (m + 1) → Input) → ℂ) (hU : InputBranchSmooth U) : OutputBranchSmooth (F.jointValue θ U) :=
  F.outputBranchSmooth_rotate _ (outputBranchSmooth_routingValue θ hθ U hU)

end
end ExchangeFillingNativeChartFamily
end BoseEinstein
