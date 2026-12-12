import BoseEinstein.ExchangeFillingNativeManyChartForm
import BoseEinstein.ExchangeFillingChartRotationSmoothWave

/-! Joint smoothness of the actual simultaneous rotation on each fixed output tag. -/
namespace BoseEinstein
namespace ExchangeFillingNativeChartFamily

open Set
open scoped BigOperators Classical
noncomputable section

open private contDiff_exchangeFilling_chartTransfer from BoseEinstein.ExchangeFillingChartRotationSmoothWave

variable {C I : Type*} [Fintype C] [DecidableEq C] [Fintype I] [DecidableEq I] {L M : SideLength}
variable (F : ExchangeFillingNativeChartFamily C L M)
local notation "S" => Option (C × Bool)
local notation "Point" => ExchangeFillingManyChartPoint C L M
local notation "Coord" => Fin 3 → ℝ
local notation "smoothOrder" => ((⊤ : ℕ∞) : WithTop ℕ∞)

/-- Fixed-tag native coordinate lift, with arbitrary origins in the two tori. -/
def outputTaggedProject (o : Torus L) (p : Torus M) : S → Coord → Point
  | none, x => .inl (localExchangeProject L o x)
  | some (c, d), x => .inr (c, d, localExchangeProject M p x)

/-- Every fixed-tag lift of the actual native output is jointly smooth. -/
def OutputBranchSmooth (V : (I → Point) → ℂ) : Prop :=
  ∀ (s : I → S) (o : I → Torus L) (p : I → Torus M),
    ContDiff ℝ smoothOrder (fun X : I → Coord ↦ V (fun i ↦ outputTaggedProject (o i) (p i) (s i) (X i)))

omit [Fintype C] [DecidableEq C] in
private theorem outputBranchSmooth_update {V : (I → Point) → ℂ} (hV : OutputBranchSmooth V)
    (s : I → S) (o : I → Torus L) (p : I → Torus M) (a : I) (b : S) (o' : Torus L) (p' : Torus M) :
    ContDiff ℝ smoothOrder (fun z : (I → Coord) × Coord ↦ V (Function.update
      (fun i ↦ outputTaggedProject (o i) (p i) (s i) (z.1 i)) a (outputTaggedProject o' p' b z.2))) := by
  let f (z : (I → Coord) × Coord) := Function.update z.1 a z.2
  have hf : ContDiff ℝ smoothOrder f := by
    apply contDiff_pi.2
    intro i
    by_cases hi : i = a
    · subst i
      simpa only [f, Function.update_self] using
        (contDiff_snd : ContDiff ℝ smoothOrder (Prod.snd : (I → Coord) × Coord → _))
    · simp only [f, Function.update_of_ne hi]
      exact (contDiff_apply ℝ Coord i).comp contDiff_fst
  have h := (hV (Function.update s a b) (Function.update o a o') (Function.update p a p')).comp hf
  convert h using 1
  funext z
  apply congrArg V
  funext i
  by_cases hi : i = a
  · subst i
    simp [f]
  · simp [f, Function.update_of_ne hi]

private theorem project_translate_origin (J : SideLength) (o p : Torus J) (x : Coord) :
    localExchangeProject J o x = localExchangeProject J p (x + localExchangeLift J p o) := by
  have h := localExchangeProject_lift J p o
  change localTorusPositionProject J (localExchangeLift J p o) + p = o at h
  simp only [localExchangeProject, localTorusPositionProject_add, add_assoc, h]

set_option maxHeartbeats 1450000 in
omit [Fintype C] in
/-- A single chart increment preserves smoothness on every actual tag assignment. -/
theorem outputBranchSmooth_increment (c : C) (a : I) {V : (I → Point) → ℂ}
    (hV : OutputBranchSmooth V) : OutputBranchSmooth (F.increment c a V) := by
  intro s o p
  let Y (X : I → Coord) (i : I) := outputTaggedProject (o i) (p i) (s i) (X i)
  let Qₗ (X : I → Coord) := X a + localExchangeLift L (F.physicalOrigin c) (o a)
  let Qₘ (X : I → Coord) := X a + localExchangeLift M (F.auxiliaryOrigin c) (p a)
  have hQₗ : ContDiff ℝ smoothOrder Qₗ := (contDiff_apply ℝ Coord a).add contDiff_const
  have hQₘ : ContDiff ℝ smoothOrder Qₘ := (contDiff_apply ℝ Coord a).add contDiff_const
  have hPhys := outputBranchSmooth_update hV s o p a none (F.physicalOrigin c) (F.auxiliaryOrigin c)
  have hAux := outputBranchSmooth_update hV s o p a (some (c, false)) (F.physicalOrigin c) (F.auxiliaryOrigin c)
  have hVY : ContDiff ℝ smoothOrder (fun X ↦ V (Y X)) := hV s o p
  cases hs : s a with
  | none =>
    have hAngle := contDiff_localExchangeAngle_project L (F.physicalOrigin c) (F.margin_pos c)
      (F.physicalFits c) (F.smooth_angle c) (F.support_angle c)
    have hC := Complex.ofRealCLM.contDiff.comp ((Real.contDiff_cos.comp (hAngle.comp hQₗ)).sub (contDiff_const (c := 1)))
    have hT := contDiff_exchangeFilling_chartTransfer L M (F.physicalOrigin c) (F.auxiliaryOrigin c)
      (F.margin_pos c) (F.physicalFits c) (F.smooth_angle c) (F.support_angle c)
      (fun (X : I → Coord) z ↦ V (Function.update (Y X) a (.inr (c, false, z)))) hAux
    have h := (hC.mul hVY).add (hT.comp (contDiff_id.prodMk hQₗ))
    convert h using 1
    funext X
    have hPos : Y X a = .inl (localExchangeProject L (F.physicalOrigin c) (Qₗ X)) := by
      simp only [Y, hs, outputTaggedProject]
      exact congrArg Sum.inl (project_translate_origin L (o a) (F.physicalOrigin c) (X a))
    change F.increment c a V (Y X) = _
    simp only [increment, hPos, Function.comp_apply]
    rfl
  | some z =>
    rcases z with ⟨d, flag⟩
    cases flag with
    | true =>
      convert (contDiff_const : ContDiff ℝ smoothOrder (fun _ : I → Coord ↦ (0 : ℂ))) using 1
      funext X
      change F.increment c a V (Y X) = 0
      simp only [increment, Y, hs, outputTaggedProject]
    | false =>
      by_cases hd : d = c
      · subst d
        have hAngle := contDiff_localExchangeAngle_project M (F.auxiliaryOrigin c) (F.margin_pos c)
          (F.auxiliaryFits c) (F.smooth_angle c) (F.support_angle c)
        have hC := Complex.ofRealCLM.contDiff.comp ((Real.contDiff_cos.comp (hAngle.comp hQₘ)).sub (contDiff_const (c := 1)))
        have hT := contDiff_exchangeFilling_chartTransfer M L (F.auxiliaryOrigin c) (F.physicalOrigin c)
          (F.margin_pos c) (F.auxiliaryFits c) (F.smooth_angle c) (F.support_angle c)
          (fun (X : I → Coord) z ↦ V (Function.update (Y X) a (.inl z))) hPhys
        have h := (hC.mul hVY).sub (hT.comp (contDiff_id.prodMk hQₘ))
        convert h using 1
        funext X
        have hPos : Y X a = .inr (c, false, localExchangeProject M (F.auxiliaryOrigin c) (Qₘ X)) := by
          simp only [Y, hs, outputTaggedProject]
          exact congrArg (fun z ↦ Sum.inr (c, false, z))
            (project_translate_origin M (p a) (F.auxiliaryOrigin c) (X a))
        change F.increment c a V (Y X) = _
        simp only [increment, hPos, eq_self, ite_true, Function.comp_apply]
        rfl
      · convert (contDiff_const : ContDiff ℝ smoothOrder (fun _ : I → Coord ↦ (0 : ℂ))) using 1
        funext X
        change F.increment c a V (Y X) = 0
        simp only [increment, Y, hs, outputTaggedProject, ite_eq_right hd]

/-- All actual per-label and per-chart rotations preserve the common smooth output core. -/
theorem outputBranchSmooth_rotate (order : List I) {V : (I → Point) → ℂ} (hV : OutputBranchSmooth V) :
    OutputBranchSmooth (F.rotate order V) := by
  induction order with
  | nil => exact hV
  | cons a order ih =>
    intro s o p
    exact (ih s o p).add (ContDiff.sum fun c _ ↦ F.outputBranchSmooth_increment c a ih s o p)

end
end ExchangeFillingNativeChartFamily
end BoseEinstein
