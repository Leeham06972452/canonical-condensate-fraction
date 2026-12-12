import BoseEinstein.ExchangeFillingNativeManyChartForm
import BoseEinstein.ExchangeFillingNativeManyChartScreenDerivative

/-! Finite form-continuity caps for the actual canonical simultaneous exchange angles. -/

namespace BoseEinstein
namespace ExchangeFillingNativeChartFamily

open Set MeasureTheory
open scoped BigOperators ENNReal
noncomputable section

open private contDiff_exchangeFillingAuxiliaryPairTest from BoseEinstein.ExchangeFillingNativeScreenAngles
open private exchangeFillingInputAngularWeight_le from BoseEinstein.ExchangeFillingNativeKineticWeightLimit

local notation "smoothOrder" => ((⊤ : ℕ∞) : WithTop ℕ∞)
local notation "Coord" => Fin 3 → ℝ
variable {C ι : Type*} [Fintype C] [DecidableEq C] [Fintype ι] [DecidableEq ι]
variable {L M : SideLength} (F : ExchangeFillingNativeChartFamily C L M)
local notation "InPoint" => ExchangeFillingManyChartInputPoint C L M

private def taggedProject (o : Torus L) (p : Torus M) : Option C → Coord → InPoint
  | none, z => .inl (localExchangeProject L o z)
  | some c, z => .inr (c, localExchangeProject M p z)

omit [Fintype C] [DecidableEq C] [Fintype ι] [DecidableEq ι] in
private theorem taggedProject_shift (o : Torus L) (p : Torus M) (s : Option C)
    (z : Coord) (j : Fin 3) (t : ℝ) :
    taggedProject o p s (z + t • (Pi.single j 1 : Coord)) = inputShiftPoint j t (taggedProject o p s z) := by
  cases s <;> simp [taggedProject, inputShiftPoint, exchangeTorusShift, localExchangeProject,
    localTorusPositionProject_add, add_right_comm]

omit [Fintype C] [DecidableEq C] in
private theorem inputDirectionalDerivative_taggedProject (o : Torus L) (p : Torus M)
    (s : ι → Option C) (θ : (ι → InPoint) → ℝ) (a : ι) (j : Fin 3) (Z : ι → Coord)
    (hθ : ContDiff ℝ 1 (fun X : ι → Coord ↦ θ (fun i ↦ taggedProject o p (s i) (X i)))) :
    inputDirectionalDerivative a j θ (fun i ↦ taggedProject o p (s i) (Z i)) =
      fderiv ℝ (fun X : ι → Coord ↦ θ (fun i ↦ taggedProject o p (s i) (X i))) Z
        (Pi.single a (Pi.single j 1)) := by
  let u : ι → Coord := Pi.single a (Pi.single j 1)
  let g (X : ι → Coord) := θ (fun i ↦ taggedProject o p (s i) (X i))
  have hP : HasDerivAt (fun t : ℝ ↦ Z + t • u) u 0 := by
    simpa only [one_smul] using (((hasDerivAt_id' (0 : ℝ)).smul_const u).const_add Z)
  have hD : HasFDerivAt g (fderiv ℝ g Z) (Z + (0 : ℝ) • u) := by
    rw [zero_smul, add_zero]
    exact (hθ.differentiable (by simp) Z).hasFDerivAt
  rw [inputDirectionalDerivative, ← (hD.comp_hasDerivAt 0 hP).deriv]
  congr 1
  funext t
  apply congrArg θ
  funext i
  by_cases hi : i = a
  · subst i
    simp only [inputShiftAt, Function.update_self, Pi.add_apply, Pi.smul_apply, u, Pi.single_eq_same,
      taggedProject_shift]
  · simp only [inputShiftAt, Function.update_of_ne hi, Pi.add_apply, Pi.smul_apply, u,
      Pi.single_eq_of_ne hi, smul_zero, add_zero]

omit [DecidableEq C] in
private theorem exists_inputDirectionalDerivative_bound_of_cover (θ : (ι → InPoint) → ℝ)
    (hθ : ∀ s : ι → Option C, ∃ o : Torus L, ∃ p : Torus M,
      ContDiff ℝ 1 (fun X : ι → Coord ↦ θ (fun i ↦ taggedProject o p (s i) (X i))))
    (a : ι) (j : Fin 3) :
    ∃ D : ℝ, ∀ x, |inputDirectionalDerivative a j θ x| ≤ D := by
  choose o p hs using hθ
  let Q : Set (ι → Coord) := Icc 0 (fun _ _ ↦ max L.val M.val)
  have hF (s : ι → Option C) : Continuous (fun Z : ι → Coord ↦
      inputDirectionalDerivative a j θ (fun i ↦ taggedProject (o s) (p s) (s i) (Z i))) := by
    simp_rw [inputDirectionalDerivative_taggedProject (o s) (p s) s θ a j _ (hs s)]
    exact ((hs s).continuous_fderiv (by norm_num)).clm_apply continuous_const
  choose D hD using fun s ↦ (isCompact_Icc (α := ι → Coord) (a := 0)
    (b := fun _ _ ↦ max L.val M.val)).exists_bound_of_continuousOn (hF s).continuousOn
  refine ⟨∑ s : ι → Option C, max 0 (D s), fun x ↦ ?_⟩
  let s (i : ι) : Option C := Sum.elim (fun _ ↦ none) (fun y ↦ some y.1) (x i)
  let Z (i : ι) := Sum.elim (localExchangeLift L (o s)) (fun y ↦ localExchangeLift M (p s) y.2) (x i)
  have hMem (i : ι) (h : Fin 3) : Z i h ∈ Icc 0 (max L.val M.val) := by
    rcases hi : x i with y | ⟨c, y⟩
    · have hY := liftedCoordinate_mem_Ico L ((y - o s) h)
      simp only [Z, hi, Sum.elim_inl, localExchangeLift, localTorusPositionLift]
      exact ⟨hY.1, hY.2.le.trans (le_max_left _ _)⟩
    · have hY := liftedCoordinate_mem_Ico M ((y - p s) h)
      simp only [Z, hi, Sum.elim_inr, localExchangeLift, localTorusPositionLift]
      exact ⟨hY.1, hY.2.le.trans (le_max_right _ _)⟩
  have hCover : (fun i ↦ taggedProject (o s) (p s) (s i) (Z i)) = x := by
    funext i
    rcases hi : x i with y | ⟨c, y⟩ <;> simp only [s, Z, hi, Sum.elim_inl, Sum.elim_inr, taggedProject,
      localExchangeProject_lift]
  have hBound := hD s Z ⟨fun i j ↦ (hMem i j).1, fun i j ↦ (hMem i j).2⟩
  rw [hCover, Real.norm_eq_abs] at hBound
  exact hBound.trans ((le_max_right _ _).trans
    (Finset.single_le_sum (fun d _ ↦ le_max_left 0 (D d)) (Finset.mem_univ s)))

omit [Fintype C] in
private theorem exists_upperScreen_cover {K r : ℝ}
    (hK : 0 < K) (hF : F.IsCanonicalUpper K) (hr : 0 < r)
    (hrL : 6 * r < L.val) (hrM : 6 * r < M.val) (b : ι) (s : ι → Option C) :
    ∃ o : Torus L, ∃ p : Torus M, ContDiff ℝ 1 (fun Z : ι → Coord ↦
      F.upperScreenAngle K r b (fun i ↦ taggedProject o p (s i) (Z i))) := by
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
      have hSupp := support_canonicalExchangeInsetCutoff_subset (H := 5 * K)
        (by linarith : K / 8 < K / 4)
      have hζ := contDiff_canonicalExchangeInsetCutoff (5 * K) (K / 8) (K / 4)
      have hArg : ContDiff ℝ smoothOrder (fun Z : ι → Coord ↦ (Z i, Z b)) :=
        (contDiff_apply ℝ Coord i).prodMk (contDiff_apply ℝ Coord b)
      rcases hs : s i with _ | d
      · exact ((contDiff_exchangeFillingCrossTorusPairTest L M (F.physicalOrigin c) (F.auxiliaryOrigin c)
          (by positivity : 0 < K / 8) hFit hr hrL hζ hSupp).comp hArg).of_le (by simp)
      · by_cases hd : d = c
        · subst d
          simp only [upperPairScreen, ite_true]
          exact ((contDiff_exchangeFillingAuxiliaryPairTest (F.auxiliaryOrigin c) (by positivity : 0 < K / 8)
            hFit hr hrM hζ hSupp).comp hArg).of_le (by simp)
        · simp only [upperPairScreen, hd, ite_false]
          exact contDiff_const

omit [Fintype C] [DecidableEq C] in
private theorem exists_lowerScreen_cover {H K r : ℝ}
    (hK : 0 < K) (hF : F.IsCanonicalLower H K) (hr : 0 < r)
    (hrL : 6 * r < L.val) (b : ι) (s : ι → Option C) :
    ∃ o : Torus L, ∃ p : Torus M, ContDiff ℝ 1 (fun Z : ι → Coord ↦
      F.lowerScreenAngle H K r b (fun i ↦ taggedProject o p (s i) (Z i))) := by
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
      have hArg : ContDiff ℝ smoothOrder (fun Z : ι → Coord ↦ (Z i, Z b)) :=
        (contDiff_apply ℝ Coord i).prodMk (contDiff_apply ℝ Coord b)
      rcases hs : s i with _ | d
      · exact ((contDiff_exchangeFillingCrossTorusPairTest L M (F.physicalOrigin c) (F.auxiliaryOrigin c)
          (by positivity : 0 < K / 4) hFit hr hrL (contDiff_canonicalExchangeLowerScreen H K)
          (fun _ hz ↦ (support_canonicalExchangeLowerScreen_subset hK hz).1)).comp hArg).of_le (by simp)
      · exact contDiff_const

omit [Fintype C] [Fintype ι] [DecidableEq ι] in
private theorem exists_inputAngularWeight_bound (c : C) (j : Fin 3) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ x : InPoint, F.inputAngularWeight c j x ≤ ENNReal.ofReal D := by
  have hCont : Continuous (fun z : Coord ↦ fderiv ℝ (F.angle c) z (Pi.single j 1)) :=
    (((F.smooth_angle c).of_le (by simp : (1 : WithTop ℕ∞) ≤ smoothOrder)).continuous_fderiv
      (by norm_num)).clm_apply continuous_const
  obtain ⟨M₀, hBound⟩ := (isCompact_Icc (α := Coord) (a := 0) (b := fun _ ↦ F.H c)).exists_bound_of_continuousOn
    hCont.continuousOn
  have hR (z : Coord) (hz : z ∈ localHalfOpenCube 0 (F.H c)) :
      fderiv ℝ (F.angle c) z (Pi.single j 1) ^ 2 ≤ M₀ ^ 2 := by
    have h0 := hBound z ⟨fun i ↦ (hz i (mem_univ i)).1, fun i ↦ by
      simpa only [Pi.zero_apply, zero_add] using (hz i (mem_univ i)).2.le⟩
    rw [Real.norm_eq_abs] at h0
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h0 2
  refine ⟨M₀ ^ 2, sq_nonneg _, fun x ↦ ?_⟩
  rcases x with x | ⟨d, y⟩
  · exact exchangeFillingInputAngularWeight_le (F.physicalOrigin c) (F.auxiliaryOrigin c)
      (F.angle c) j hR (.inl x)
  · by_cases hd : d = c
    · subst d
      have h := exchangeFillingInputAngularWeight_le (F.physicalOrigin c) (F.auxiliaryOrigin c)
        (F.angle c) j hR (.inr y)
      simpa [inputAngularWeight, angularWeight, tagRoute, livingFeature] using h
    · simp [inputAngularWeight, angularWeight, tagRoute, livingFeature, hd]

section KineticWeights

variable {m : ℕ}
local notation "Q" => Fin (m + 1) × Fin 3
local notation "Θ" => Fin (m + 1) → (Fin (m + 1) → InPoint) → ℝ

omit [Fintype ι] [DecidableEq ι] in
private theorem exists_kineticWeight_bound_of_cover (θ : Θ)
    (hθ : ∀ (b : Fin (m + 1)) (s : Fin (m + 1) → Option C), ∃ o : Torus L, ∃ p : Torus M,
      ContDiff ℝ 1 (fun X : Fin (m + 1) → Coord ↦ θ b (fun i ↦ taggedProject o p (s i) (X i)))) :
    ∃ B : Q → ℝ, (∀ q, 0 ≤ B q) ∧ ∀ q x, F.kineticWeight θ q x ≤ ENNReal.ofReal (B q) := by
  choose S hS using fun (q : Q) b ↦ exists_inputDirectionalDerivative_bound_of_cover
    (θ b) (hθ b) q.1 q.2
  choose R hR₀ hR using fun c j ↦ F.exists_inputAngularWeight_bound c j
  let Bs (q : Q) := ∑ b, S q b ^ 2
  let Br (q : Q) := ∑ c, R c q.2
  have hBs (q : Q) : 0 ≤ Bs q := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hBr (q : Q) : 0 ≤ Br q := Finset.sum_nonneg fun _ _ ↦ hR₀ _ _
  refine ⟨fun q ↦ Bs q + Br q, fun q ↦ add_nonneg (hBs q) (hBr q), fun q x ↦ ?_⟩
  have hStageS : screeningWeight θ q.1 q.2 x ≤ ENNReal.ofReal (Bs q) := by
    apply ENNReal.ofReal_le_ofReal
    apply Finset.sum_le_sum
    intro b _
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hS q b x) 2
  have hStageR : (∑ c, F.inputAngularWeight c q.2 (x q.1) * ENNReal.ofReal (Real.cos (θ q.1 x) ^ 2)) ≤
      ENNReal.ofReal (Br q) := by
    unfold Br
    rw [ENNReal.ofReal_sum_of_nonneg (fun c _ ↦ hR₀ c q.2)]
    apply Finset.sum_le_sum
    intro c _
    have hCos : ENNReal.ofReal (Real.cos (θ q.1 x) ^ 2) ≤ 1 := by
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (by nlinarith only [Real.sin_sq_add_cos_sq (θ q.1 x), sq_nonneg (Real.sin (θ q.1 x))])
    calc
      _ ≤ F.inputAngularWeight c q.2 (x q.1) * 1 := mul_le_mul_of_nonneg_left hCos zero_le
      _ ≤ _ := by rw [mul_one]; exact hR c q.2 (x q.1)
  rw [ENNReal.ofReal_add (hBs q) (hBr q)]
  exact add_le_add hStageS hStageR

omit [Fintype ι] [DecidableEq ι] in
/-- The exact upper screen and rotation weight has a finite cap in each occupied total-number form sector. -/
theorem exists_kineticWeight_upperScreenAngle_bound {K r : ℝ}
    (hK : 0 < K) (hF : F.IsCanonicalUpper K) (hr : 0 < r) (hrL : 6 * r < L.val) (hrM : 6 * r < M.val) :
    ∃ B : Q → ℝ, (∀ q, 0 ≤ B q) ∧ ∀ q x, F.kineticWeight (F.upperScreenAngle K r) q x ≤ ENNReal.ofReal (B q) :=
  F.exists_kineticWeight_bound_of_cover _ (F.exists_upperScreen_cover hK hF hr hrL hrM)

omit [Fintype ι] [DecidableEq ι] in
/-- The exact lower screen and rotation weight has a finite cap in each occupied total-number form sector. -/
theorem exists_kineticWeight_lowerScreenAngle_bound {H K r : ℝ}
    (hK : 0 < K) (hF : F.IsCanonicalLower H K) (hr : 0 < r) (hrL : 6 * r < L.val) :
    ∃ B : Q → ℝ, (∀ q, 0 ≤ B q) ∧ ∀ q x, F.kineticWeight (F.lowerScreenAngle H K r) q x ≤ ENNReal.ofReal (B q) :=
  F.exists_kineticWeight_bound_of_cover _ (F.exists_lowerScreen_cover hK hF hr hrL)

end KineticWeights

end
end ExchangeFillingNativeChartFamily
end BoseEinstein
