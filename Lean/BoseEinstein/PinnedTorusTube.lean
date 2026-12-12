import BoseEinstein.PinnedBridgeCompact
import BoseEinstein.CycleHeatDecay

/-!
# Uniform tubes for pinned paths on the torus

A bounded local lift supplies a term of the winding sum. A common
compact family of scalar noises gives a uniform lower bound for that
term, measured relative to the unrestricted endpoint density.
-/

namespace BoseEinstein

open MeasureTheory ProbabilityTheory Set
open OAI.HardSphere OAI.HardSphere.Wiener
open scoped ENNReal

noncomputable section

private theorem exists_windingDisplacement_eq (b : Box) (p : LabelledEndpoints b)
    (z : ConfigurationDisplacement b) (hz : displaceConfiguration b p.1 z = p.2) :
    ∃ n : Direction b → ℤ, windingDisplacement b p n = z := by
  have h (j : Direction b) : ∃ n : ℤ, liftedCoordinate b.side (configurationFlat b (p.2 - p.1) j) +
      (n : ℝ) * b.side.val = z j := by
    let x := liftedCoordinate b.side (configurationFlat b (p.2 - p.1) j)
    have hj := congrFun (congrFun hz j.1) j.2
    change p.1 j.1 j.2 + (z j : AddCircle b.side.val) = p.2 j.1 j.2 at hj
    have hx : (x : AddCircle b.side.val) = p.2 j.1 j.2 - p.1 j.1 j.2 :=
      (AddCircle.equivIco b.side.val 0).symm_apply_apply _
    have hZero : ((z j - x : ℝ) : AddCircle b.side.val) = 0 := by
      rw [AddCircle.coe_sub, hx, ← hj]
      abel
    obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff (p := b.side.val) (x := z j - x)).mp hZero
    refine ⟨n, ?_⟩
    change x + (n : ℝ) * b.side.val = z j
    rw [zsmul_eq_mul] at hn
    linarith
  choose n hn using h
  exact ⟨n, funext hn⟩

private theorem gaussianPDF_le_of_abs_le {t R z : ℝ} (hz : |z| ≤ R) :
    gaussianPDF 0 (2 * t).toNNReal R ≤ gaussianPDF 0 (2 * t).toNNReal z := by
  have hsq : z ^ 2 ≤ R ^ 2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg z) hz 2
  apply ENNReal.ofReal_le_ofReal
  simp only [gaussianPDFReal, sub_zero]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (by linarith) (by positivity))

private theorem bridgeTrajectory_torusDistance_lt_of_coordinateTube (b : Box) {t ε : ℝ}
    (ht : 0 < t) (hε : 0 < ε) (X : Configuration b) (z : ConfigurationDisplacement b)
    (β g : CoordinatePaths b.particles)
    (hβ : ∀ j, dist (β j) (g j) < ε / (3 * Real.sqrt (2 * t))) :
    ∀ s i, torusDistance b.side (bridgeTrajectory b t ((z, β), X) s i)
      (bridgeTrajectory b t ((z, g), X) s i) < ε := by
  let σ := Real.sqrt (2 * t)
  have hσ : 0 < σ := Real.sqrt_pos.mpr (by positivity)
  have hC (s : Time) (i : Fin b.particles) (j : Fin 3) :
      dist (bridgeTrajectory b t ((z, β), X) s i j) (bridgeTrajectory b t ((z, g), X) s i j) < ε / 3 := by
    have hSub : dist (bridgeTrajectory b t ((z, β), X) s i j) (bridgeTrajectory b t ((z, g), X) s i j) =
        ‖((σ * (β (i, j) s - g (i, j) s) : ℝ) : AddCircle b.side.val)‖ := by
      let u := (s : ℝ) * z (i, j)
      change dist (X i j + ((u + σ * β (i, j) s : ℝ) : AddCircle b.side.val))
        (X i j + ((u + σ * g (i, j) s : ℝ) : AddCircle b.side.val)) = _
      rw [dist_eq_norm, add_sub_add_left_eq_sub, ← AddCircle.coe_sub]
      congr 2
      ring
    rw [hSub]
    calc
      _ ≤ ‖σ * (β (i, j) s - g (i, j) s)‖ := QuotientAddGroup.norm_mk_le_norm
      _ = σ * dist (β (i, j) s) (g (i, j) s) := by
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos hσ, Real.dist_eq]
      _ < σ * (ε / (3 * σ)) := mul_lt_mul_of_pos_left
        ((ContinuousMap.dist_apply_le_dist s).trans_lt (hβ (i, j))) hσ
      _ = ε / 3 := by field_simp
  intro s i
  apply (Real.sqrt_lt' hε).mpr
  calc
    _ ≤ ∑ _j : Fin 3, (ε / 3) ^ 2 := Finset.sum_le_sum (fun j _ ↦
      pow_le_pow_left₀ dist_nonneg (hC s i j).le _)
    _ < ε ^ 2 := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
      nlinarith [sq_pos_of_pos hε]

private theorem exists_uniform_bridgeEndpointKernel_const_one_le {t : ℝ} (ht : 0 < t) :
    ∃ C : ℝ≥0∞, 0 < C ∧ C ≠ ∞ ∧ ∀ (b : Box), 1 ≤ b.side.val →
      ∀ p : LabelledEndpoints b, bridgeEndpointKernel b t (fun _ ↦ 1) p ≤ C ^ b.particles := by
  obtain ⟨M, c, q, hM, hc, hq, _, hEnv⟩ :=
    exists_cycleHeat_exponential_envelope ht (show 0 < (1 / 2 : ℝ) by norm_num) (by norm_num)
  refine ⟨ENNReal.ofReal (2 * (M * q)), ENNReal.ofReal_pos.mpr (by positivity), ENNReal.ofReal_ne_top, ?_⟩
  intro b hL p
  have hF (i : Fin b.particles) :
      freeTorusHeatKernel b.side t (p.1 i) (p.2 i) ≤ ENNReal.ofReal (2 * (M * q)) := by
    let f := freeTorusHeatKernel b.side t (p.1 i) (p.2 i)
    have hf : f ≠ ∞ := freeTorusHeatKernel_ne_top b.side ht _ _
    have h := hEnv b.side hL 1 Nat.one_pos (p.1 i) (p.2 i)
    simp only [Nat.cast_one, one_mul, pow_one] at h
    have hR := ENNReal.toReal_mono ENNReal.ofReal_ne_top h
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by norm_num : 0 ≤ (1 / 2 : ℝ)),
      ENNReal.toReal_ofReal (by positivity : 0 ≤ M * q * Real.exp (-c * torusDistance b.side (p.1 i) (p.2 i)))] at hR
    have hx : M * q * Real.exp (-c * torusDistance b.side (p.1 i) (p.2 i)) ≤ M * q :=
      mul_le_of_le_one_right (mul_nonneg hM.le hq.le)
        (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc.le) (Real.sqrt_nonneg _)))
    change f ≤ _
    rw [← ENNReal.ofReal_toReal hf]
    exact ENNReal.ofReal_le_ofReal (by change (1 / 2 : ℝ) * f.toReal ≤ _ at hR; linarith)
  rw [bridgeEndpointKernel_const_one_eq_prod]
  calc
    _ ≤ ∏ _i : Fin b.particles, ENNReal.ofReal (2 * (M * q)) := Finset.prod_le_prod (fun i _ ↦ hF i)
    _ = _ := by simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

set_option maxHeartbeats 1050000 in
/-- The pinned torus tube contributes a uniform fraction of the
unrestricted endpoint density. The weight may include any constraints
satisfied throughout the tube. -/
theorem exists_bridgeEndpointKernel_tube_fraction_lower {t ε R : ℝ}
    (ht : 0 < t) (hε : 0 < ε) (K : Set C(Time, ℝ)) (hK : IsCompact K)
    (hPin : ∀ g ∈ K, g 0 = 0 ∧ g 1 = 0) :
    ∃ p : ℝ≥0∞, 0 < p ∧ p ≤ 1 ∧ ∀ (b : Box), 1 ≤ b.side.val →
      ∀ (e : LabelledEndpoints b) (z : ConfigurationDisplacement b) (g : CoordinatePaths b.particles),
      displaceConfiguration b e.1 z = e.2 → (∀ j, |z j| ≤ R) → (∀ j, g j ∈ K) →
      ∀ (w : ConfigurationPath b.particles b.side → ℝ≥0∞),
      (∀ ω, (∀ s i, torusDistance b.side (ω s i) (bridgeTrajectory b t ((z, g), e.1) s i) < ε) →
        1 ≤ w ω) →
      p ^ b.particles * bridgeEndpointKernel b t (fun _ ↦ 1) e ≤ bridgeEndpointKernel b t w e := by
  let δ := ε / (3 * Real.sqrt (2 * t))
  have hδ : 0 < δ := div_pos hε (by positivity)
  obtain ⟨q, hq, _, hTube⟩ := exists_uniform_coordinateBridge_ball_lower K hK hPin hδ
  obtain ⟨C, hC, hCtop, hUpper⟩ := exists_uniform_bridgeEndpointKernel_const_one_le ht
  let d := gaussianPDF 0 (2 * t).toNNReal R
  have hd : 0 < d := gaussianPDF_pos 0
    (Real.toNNReal_pos.mpr (by positivity : 0 < 2 * t)).ne' _
  let u := (d * q) ^ (3 : ℕ)
  have hu : 0 < u := ENNReal.pow_pos (ENNReal.mul_pos hd.ne' hq.ne') 3
  let p := min (u / C) 1
  refine ⟨p, lt_min (ENNReal.div_pos hu.ne' hCtop) zero_lt_one, min_le_right _ _,
    fun b hL e z g hz hBound hG w hw ↦ ?_⟩
  obtain ⟨n, hn⟩ := exists_windingDisplacement_eq b e z hz
  have hPDF : d ^ (3 * b.particles) ≤ displacementPDF b t z := by
    unfold displacementPDF
    rw [← show Fintype.card (Direction b) = 3 * b.particles by simp [Direction, Fintype.card_prod, mul_comm],
      ← Finset.card_univ, ← Finset.prod_const]
    exact Finset.prod_le_prod (fun j _ ↦ gaussianPDF_le_of_abs_le (hBound j))
  let E : Set (CoordinatePaths b.particles) := univ.pi (fun j ↦ Metric.ball (g j) δ)
  have hE : MeasurableSet E := MeasurableSet.univ_pi (fun _ ↦ Metric.isOpen_ball.measurableSet)
  have hMass : q ^ (3 * b.particles) ≤ bridgeWeightAverage b t w e.1 z := by
    refine (hTube b.particles g hG).trans ?_
    change coordinateBridge b.particles E ≤ _
    rw [← one_mul (coordinateBridge b.particles E), ← lintegral_indicator_const hE]
    apply lintegral_mono
    intro β
    by_cases hβ : β ∈ E
    · rw [Set.indicator_of_mem hβ]
      exact hw _ (bridgeTrajectory_torusDistance_lt_of_coordinateTube b ht hε e.1 z β g
        (mem_univ_pi.mp hβ))
    · rw [Set.indicator_of_notMem hβ]
      exact bot_le
  have hTerm : u ^ b.particles ≤ bridgeEndpointKernel b t w e := by
    calc
      _ = d ^ (3 * b.particles) * q ^ (3 * b.particles) := by rw [← mul_pow, pow_mul]
      _ ≤ displacementPDF b t z * bridgeWeightAverage b t w e.1 z := mul_le_mul' hPDF hMass
      _ ≤ _ := by
        rw [← hn]
        exact ENNReal.le_tsum (f := fun j : Direction b → ℤ ↦
          displacementPDF b t (windingDisplacement b e j) *
            bridgeWeightAverage b t w e.1 (windingDisplacement b e j)) n
  have hpC : p * C ≤ u := calc
    _ ≤ u / C * C := mul_le_mul' (min_le_left (u / C) 1) le_rfl
    _ = u := ENNReal.div_mul_cancel hC.ne' hCtop
  calc
    _ ≤ p ^ b.particles * C ^ b.particles := mul_le_mul' le_rfl (hUpper b hL e)
    _ ≤ _ := by rw [← mul_pow]; exact (pow_le_pow_left' hpC _).trans hTerm

end
end BoseEinstein
