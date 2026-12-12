import BoseEinstein.ExchangeFillingNativeManyChartKineticEnvelope
import BoseEinstein.ExchangeFillingNativeManyChartUpperGradientBound

/-! A uniform quadratic pure kinetic bound for the actual upper exchange. -/
namespace BoseEinstein
namespace ExchangeFillingNativeChartFamily

open Filter MeasureTheory Set
open scoped Classical ENNReal BigOperators

open private exists_inputAngularWeight_bound from BoseEinstein.ExchangeFillingNativeManyChartWeightBound
open private kineticWeight_toReal_le from BoseEinstein.ExchangeFillingNativeManyChartForm

noncomputable section

variable {C : Type*} [Fintype C] [DecidableEq C] [MeasurableSpace C] [MeasurableSingletonClass C]
variable {L M : SideLength} (F : ExchangeFillingNativeChartFamily C L M)

private theorem crossCollision_le_numberProduct {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (R : Set (X × Y)) (z : CoherentPositionConfiguration X × CoherentPositionConfiguration Y) :
    localExchangeCrossCollision R z ≤ (z.1.1 : ℝ≥0∞) * (z.2.1 : ℝ≥0∞) := by
  unfold localExchangeCrossCollision
  calc
    _ ≤ ∑ _ : Fin z.1.1, ∑ _ : Fin z.2.1, (1 : ℝ≥0∞) := Finset.sum_le_sum (fun i _ ↦ Finset.sum_le_sum (fun j _ ↦ by
      by_cases h : (z.1.2 i, z.2.2 j) ∈ R <;> simp [h]))
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]

private theorem auxCollision_le_numberSquared {X : Type*} [MeasurableSpace X]
    (R : Set (X × X)) (z : CoherentPositionConfiguration X) :
    localExchangeAuxCollision R z ≤ (z.1 : ℝ≥0∞) ^ 2 := by
  unfold localExchangeAuxCollision coherentPositionFactorialObservable
  calc
    _ ≤ ∑ _ : Fin 2 ↪ Fin z.1, (1 : ℝ≥0∞) := Finset.sum_le_sum (fun e _ ↦ by
      by_cases h : (z.2 (e 0), z.2 (e 1)) ∈ R <;> simp [h])
    _ = (Fintype.card (Fin 2 ↪ Fin z.1) : ℝ≥0∞) := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    _ ≤ (z.1 : ℝ≥0∞) ^ 2 := by
      have hInj : Function.Injective (fun e : Fin 2 ↪ Fin z.1 ↦ (e : Fin 2 → Fin z.1)) := fun _ _ h ↦ DFunLike.ext' h
      have h := Fintype.card_le_of_injective _ hInj
      rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin] at h
      exact_mod_cast h

omit [Fintype C] [DecidableEq C] [MeasurableSpace C] [MeasurableSingletonClass C] in
private theorem upperScreenCollision_le_countSquared (K r : ℝ) (c : C)
    (z : CoherentPositionConfiguration (Torus L) × CoherentPositionConfiguration (Torus M)) (N : ℕ)
    (hL : z.1.1 ≤ N) (hM : z.2.1 ≤ N) : F.upperScreenCollision K r c z ≤ 2 * (N : ℝ≥0∞) ^ 2 := by
  unfold upperScreenCollision
  rw [two_mul]
  apply add_le_add
  · refine (crossCollision_le_numberProduct _ z).trans ?_
    rw [pow_two]
    exact mul_le_mul' (Nat.cast_le.mpr hL) (Nat.cast_le.mpr hM)
  · exact (auxCollision_le_numberSquared _ z.2).trans (pow_le_pow_left' (Nat.cast_le.mpr hM) 2)

set_option maxHeartbeats 2900000 in
/-- The entire measured upper kinetic increment grows at most quadratically
in the incident total number, uniformly in the actual bosonic form waves. -/
theorem exists_sum_integral_upperKineticWeight_le_countSquared {K r : ℝ}
    (hK : 0 < K) (hF : F.IsCanonicalUpper K) (hr : 0 < r) (hrL : 6 * r < L.val)
    (hrM : 6 * r < M.val) (hSmall : 3 * r ≤ K / 16) :
    ∃ D > (0 : ℝ), ∀ {m : ℕ} (k : Option C → ℕ) (E : (Σ s, Fin (k s)) ≃ Fin (m + 1))
      (u : ∀ s, Jet (inputSpeciesBox L M k s)),
      (∀ s, IsBosonic (inputSpeciesBox L M k s) (u s).1) → (∀ s, ‖(u s).1‖ = 1) →
      (∑ q : Fin (m + 1) × Fin 3, ∫ x, (F.kineticWeight (F.upperScreenAngle K r) q x).toReal *
        ‖(symmetricProductJetAt L M k E u).1 x‖ ^ 2 ∂Measure.pi (fun _ : Fin (m + 1) ↦ inputVolume C L M)) ≤
          D * ((m + 1 : ℕ) : ℝ) ^ 2 := by
  obtain ⟨B, hB, hBnd⟩ := exists_upperFullGradient_le_upperScreenCollision (C := C)
  choose R hR hRot using fun (c : C) (j : Fin 3) ↦ exists_inputAngularWeight_bound F c j
  let A := ∑ j : Fin 3, ∑ c, R c j
  have hA : 0 ≤ A := Finset.sum_nonneg fun j _ ↦ Finset.sum_nonneg fun c _ ↦ hR c j
  let D := 1 + 2 * (Fintype.card C : ℝ) * (B / r ^ 2) + A
  refine ⟨D, by positivity, fun {m} k E u hBos hNorm ↦ ?_⟩
  let Q := Fin (m + 1) × Fin 3
  let ν := Measure.pi (fun _ : Fin (m + 1) ↦ inputVolume C L M)
  let f := (symmetricProductJetAt L M k E u).1
  let θ := F.upperScreenAngle K r (ι := Fin (m + 1))
  let G := manyChartScreenGradient θ
  have hUnit : ‖f‖ = 1 := by rw [norm_symmetricProductJetAt_wave L M k E u hBos]; simp [hNorm]
  have hCount : (∑ t, k t) = m + 1 := by
    simpa only [Fintype.card_sigma, Fintype.card_fin] using Fintype.card_congr E
  have hCountLe (t : Option C) : k t ≤ m + 1 := hCount ▸ Finset.single_le_sum (f := k) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ t)
  let hL (c : C) : 5 * K ≤ L.val := hF.1 c ▸ F.physicalFits c
  let hM (c : C) : 5 * K ≤ M.val := hF.1 c ▸ F.auxiliaryFits c
  let V (c : C) (xy : Configuration (inputSpeciesBox L M k none) × Configuration (inputSpeciesBox L M k (some c))) : ℝ≥0∞ :=
    ENNReal.ofReal (B / r ^ 2) * F.upperScreenCollision K r c (⟨k none, xy.1⟩, ⟨k (some c), xy.2⟩)
  have hV (c : C) : Measurable (V c) := measurable_const.mul ((F.measurable_upperScreenCollision hK c (hL c) (hM c)).comp
    (((measurable_coherentPosition_mk (k none)).comp measurable_fst).prodMk
      ((measurable_coherentPosition_mk (k (some c))).comp measurable_snd)))
  obtain ⟨P, hP, hWeight⟩ := F.exists_kineticWeight_upperScreenAngle_bound (m := m) hK hF hr hrL hrM
  let grad (q : Q) (x : Fin (m + 1) → ExchangeFillingManyChartInputPoint C L M) := ∑ a, inputDirectionalDerivative q.1 q.2 (θ a) x ^ 2
  have hGrad₀ (q : Q) (x) : 0 ≤ grad q x := Finset.sum_nonneg (fun _ _ ↦ sq_nonneg _)
  have hGradWeight (q : Q) (x) : ENNReal.ofReal (grad q x) ≤ F.kineticWeight θ q x := le_self_add
  have hGradBound (x) : G x ≤ ∑ q, P q := Finset.sum_le_sum (fun q _ ↦ (ENNReal.ofReal_le_ofReal_iff (hP q)).mp ((hGradWeight q x).trans (hWeight q x)))
  have hAngle := F.upperScreenAngle_eq_manyChartScreenAngle (N := m + 1) K r
  have hMeas := F.measurable_upperScreenAngle K r (ι := Fin (m + 1))
  have hDiff (a i : Fin (m + 1)) (j : Fin 3) := F.inputDirectionallyDifferentiable_upperScreenAngle hK hF hr hrL hrM i a j
  have hGle : (∫⁻ x, ENNReal.ofReal (G x) * ENNReal.ofReal (‖f x‖ ^ 2) ∂ν) ≤
      ∑ c, ∫⁻ xy, V c xy ∂((inputJetPositionLaw L M k none (u none)).prod (inputJetPositionLaw L M k (some c) (u (some c)))) := by
    unfold G θ
    rw [hAngle]
    refine F.lintegral_manyChartScreenGradient_le_chartMajorants L M k E u hBos hNorm _ r true
      (fun a ↦ by rw [← hAngle]; exact hMeas a) (fun a i j ↦ by rw [← hAngle]; exact hDiff a i j)
      (∑ q, P q) (by rw [← hAngle]; exact hGradBound) V hV ?_
    intro c z
    exact hBnd L M F c hK (hL c) (hM c) hr hrL hrM hSmall (⟨k none, z none⟩, ⟨k (some c), z (some c)⟩)
  let eN := (((m + 1 : ℕ) : ℝ≥0∞))
  let S := 2 * (Fintype.card C : ℝ) * (B / r ^ 2) * ((m + 1 : ℕ) : ℝ) ^ 2
  have hS : 0 ≤ S := by positivity
  have hGle' : (∫⁻ x, ENNReal.ofReal (G x) * ENNReal.ofReal (‖f x‖ ^ 2) ∂ν) ≤ ENNReal.ofReal S := by
    refine hGle.trans ?_
    have hSum : (∑ _ : C, ENNReal.ofReal (B / r ^ 2) * (2 * eN ^ 2)) = ENNReal.ofReal S := by
      unfold S eN
      have hBC : 0 ≤ B / r ^ 2 := by positivity
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
        ENNReal.ofReal_pow (Nat.cast_nonneg _)]
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ENNReal.ofReal_ofNat, ENNReal.ofReal_natCast]
      ring
    rw [← hSum]
    apply Finset.sum_le_sum
    intro c _
    let U := inputJetPositionLaw L M k none (u none)
    let V' := inputJetPositionLaw L M k (some c) (u (some c))
    let : IsProbabilityMeasure U := isProbabilityMeasure_inputJetPositionLaw L M k none (u none) (hNorm none)
    let : IsProbabilityMeasure V' := isProbabilityMeasure_inputJetPositionLaw L M k (some c) (u (some c)) (hNorm (some c))
    let cap : ℝ≥0∞ := ENNReal.ofReal (B / r ^ 2) * (2 * eN ^ 2)
    have hCap (xy : Configuration (inputSpeciesBox L M k none) × Configuration (inputSpeciesBox L M k (some c))) :
        V c xy ≤ cap := mul_le_mul' le_rfl (upperScreenCollision_le_countSquared F K r c
      (⟨k none, xy.1⟩, ⟨k (some c), xy.2⟩) (m + 1) (hCountLe none) (hCountLe (some c)))
    calc
      _ ≤ ∫⁻ _, cap ∂(U.prod V') := lintegral_mono hCap
      _ = _ := by rw [lintegral_const, measure_univ, mul_one]
  have hGradMeas (q : Q) : Measurable (grad q) := Finset.measurable_sum _ (fun a _ ↦
    (measurable_inputDirectionalDerivative q.1 q.2 (hMeas a) (hDiff a q.1 q.2)).pow_const 2)
  have hG₀ (x) : 0 ≤ G x := Finset.sum_nonneg (fun q _ ↦ hGrad₀ q x)
  have hGI := integrable_weighted_norm_sq G (Finset.measurable_sum _ (fun q _ ↦ hGradMeas q)) hG₀ hGradBound f
  have hGR : (∫ x, G x * ‖f x‖ ^ 2 ∂ν) ≤ S := by
    have hMeasure := ofReal_integral_eq_lintegral_ofReal hGI (Eventually.of_forall (fun x ↦ mul_nonneg (hG₀ x) (sq_nonneg _)))
    simp only [ENNReal.ofReal_mul (hG₀ _)] at hMeasure
    exact (ENNReal.ofReal_le_ofReal_iff hS).mp (hMeasure.le.trans hGle')
  let W (q : Q) (x : Fin (m + 1) → ExchangeFillingManyChartInputPoint C L M) := (F.kineticWeight θ q x).toReal
  have hW (q : Q) (x) : W q x ≤ grad q x + ∑ c, R c q.2 := by
    refine (ENNReal.toReal_mono (b := ENNReal.ofReal (grad q x + ∑ c, R c q.2)) ENNReal.ofReal_ne_top ?_).trans_eq ?_
    · rw [ENNReal.ofReal_add (hGrad₀ q x) (Finset.sum_nonneg (fun c _ ↦ hR c q.2)), ENNReal.ofReal_sum_of_nonneg (fun c _ ↦ hR c q.2)]
      apply add_le_add le_rfl
      apply Finset.sum_le_sum
      intro c _
      have hCos : ENNReal.ofReal (Real.cos (θ q.1 x) ^ 2) ≤ 1 := by
        rw [← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal (by nlinarith only [Real.sin_sq_add_cos_sq (θ q.1 x), sq_nonneg (Real.sin (θ q.1 x))])
      exact (mul_le_mul' le_rfl hCos).trans (by rw [mul_one]; exact hRot c q.2 (x q.1))
    · exact ENNReal.toReal_ofReal (add_nonneg (hGrad₀ q x) (Finset.sum_nonneg (fun c _ ↦ hR c q.2)))
  have hWI (q : Q) := integrable_weighted_norm_sq (W q) (F.measurable_kineticWeight θ hMeas q (fun a ↦ hDiff a q.1 q.2)).ennreal_toReal
    (fun _ ↦ ENNReal.toReal_nonneg) (kineticWeight_toReal_le F θ q (hP q) (hWeight q)) f
  have hConstI := integrable_weighted_norm_sq (fun _ ↦ ((m + 1 : ℕ) : ℝ) * A) measurable_const (fun _ ↦ by positivity) (fun _ ↦ le_rfl) f
  have hSumW (x) : (∑ q : Q, W q x) ≤ G x + ((m + 1 : ℕ) : ℝ) * A := by
    calc
      _ ≤ ∑ q : Q, (grad q x + ∑ c, R c q.2) := Finset.sum_le_sum (fun q _ ↦ hW q x)
      _ = _ := by rw [Finset.sum_add_distrib]; simp [Q, G, grad, manyChartScreenGradient, A, nsmul_eq_mul, Fintype.sum_prod_type]
  change (∑ q : Q, ∫ x, W q x * ‖f x‖ ^ 2 ∂ν) ≤ _
  rw [← integral_finsetSum _ (fun q _ ↦ hWI q)]
  have hI := integral_mono_ae (integrable_finsetSum _ (fun q _ ↦ hWI q)) (hGI.add hConstI) (Eventually.of_forall (fun x ↦ by
    change (∑ q, W q x * ‖f x‖ ^ 2) ≤ G x * ‖f x‖ ^ 2 + (((m + 1 : ℕ) : ℝ) * A) * ‖f x‖ ^ 2
    rw [← Finset.sum_mul, ← add_mul]
    exact mul_le_mul_of_nonneg_right (hSumW x) (sq_nonneg _)))
  simp only [Pi.add_apply] at hI
  rw [integral_add hGI hConstI, integral_const_mul, integral_lp_norm_sq, hUnit, one_pow, mul_one] at hI
  have hm : 1 ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le m)
  refine hI.trans ((add_le_add hGR le_rfl).trans ?_)
  unfold S D
  nlinarith only [mul_nonneg hA (show 0 ≤ (((m + 1 : ℕ) : ℝ) - 1) * ((m + 1 : ℕ) : ℝ) by positivity), sq_nonneg ((m + 1 : ℕ) : ℝ)]

end
end ExchangeFillingNativeChartFamily
end BoseEinstein
