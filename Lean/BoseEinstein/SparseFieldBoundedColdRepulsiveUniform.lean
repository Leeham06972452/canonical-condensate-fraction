import BoseEinstein.SparseFieldBoundedColdRepulsiveSmoothing
import BoseEinstein.SparseFieldSmoothingClocks
import BoseEinstein.SparseFieldTorusSmoothingMesh

/-! Uniform repulsive smoothing and its balanced coarse-mesh consequence. -/
namespace BoseEinstein

open MeasureTheory Filter Set
open OAI.HardSphere
open scoped ENNReal

noncomputable section

set_option backward.isDefEq.respectTransparency false

set_option maxHeartbeats 1800000 in
/-- The repulsive smoothing constants depend on the chemical charge and
the heat return bound, uniformly in all bounded nonnegative fields. -/
theorem exists_boundedColdRepulsiveGaussianSmoothing_of_charge (M : ℝ) :
    ∃ B G : ℝ, 0 ≤ B ∧ 0 ≤ G ∧
      ∀ (b : Box) (v : BoundedRepulsion) (T : Temperature) {K : ℝ},
        1 ≤ K → K ^ 2 ≤ T.val⁻¹ → 4 * K < b.side.val →
        ∀ μ : ℝ, 0 ≤ μ → μ * K ^ 2 ≤ M →
        ∀ {w : Torus b.side → ℝ}, Measurable w → (∀ᵐ x ∂volume, ContinuousAt w x) →
        (∀ x, 0 ≤ w x) → ∀ {C : ℝ}, (∀ x, w x ≤ C) →
        let q := staticFieldSectorWeight b (.bounded v) T w (-1) μ
        let ρ (j : Fin (b.particles + 1)) (x : Torus b.side) :=
          ENNReal.ofReal (q j) * canonicalStaticFieldCutOneBodyDensity (b.withParticles j) (.bounded v) T w (-1) x
        ∃ t : ℝ, K ^ 2 / 4 ≤ t ∧ t ≤ K ^ 2 ∧
          ∀ j : Fin (b.particles + 1), ∃ bath : Fin 2 → Fin (b.particles + 1), ∀ᵐ x ∂volume,
            ρ j x ≤ ENNReal.ofReal B + ENNReal.ofReal G *
              ∑ k : Fin 2, ∫⁻ y, freeTorusHeatKernel b.side t x y * ρ (bath k) y := by
  obtain ⟨H, hH, hGaussian⟩ := exists_sparseField_freeTorusHeatKernel_gaussian_bound
  let G := Real.exp (2 * M)
  let B := G * (8 * H)
  have hG₀ : 0 ≤ G := Real.exp_nonneg _
  have hB₀ : 0 ≤ B := by dsimp only [B]; positivity
  refine ⟨B, G, hB₀, hG₀, ?_⟩
  intro b v T K hK hLong hSide μ hμ hμK w hw hwc hw₀ C hwC q ρ
  have hK₀ : 0 < K := zero_lt_one.trans_le hK
  obtain ⟨p, hLo, hHi, _⟩ := exists_sparseFieldDyadicClock T hK₀ hLong
  let s := coldDyadicWindow T p
  let t := s / 2
  have hs : 0 < s := coldDyadicWindow_pos T p
  have ht : 0 < t := half_pos hs
  have hsLo : 1 / 2 ≤ s := by
    have hKsq : 1 ≤ K ^ 2 := one_le_pow₀ hK
    change K ^ 2 / 4 ≤ s / 2 at hLo
    linarith only [hKsq, hLo]
  have hsHi : s ≤ 2 * K ^ 2 := by
    change s / 2 ≤ K ^ 2 at hHi
    linarith only [hHi]
  have hL : 1 ≤ b.side.val := by linarith only [hSide, hK]
  have hsSide : s ≤ b.side.val ^ 2 := by
    have hSquare := pow_le_pow_left₀ (show 0 ≤ 4 * K by positivity) hSide.le 2
    nlinarith only [hsHi, hSquare, sq_nonneg K]
  have hSqrt : 1 / 2 ≤ Real.sqrt s := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    exact Real.sqrt_le_sqrt (by nlinarith only [hsLo])
  have hReturn : freeTorusHeatKernel b.side s 0 0 ≤ ENNReal.ofReal (8 * H) := by
    have h := hGaussian b.side hs hsSide 0 0
    have hZero : torusDistance b.side 0 0 = 0 := by simp [torusDistance]
    rw [hZero, zero_pow (by decide : (2 : ℕ) ≠ 0), neg_zero, zero_div, Real.exp_zero, mul_one] at h
    refine h.trans (ENNReal.ofReal_le_ofReal ?_)
    rw [div_le_iff₀ (pow_pos (Real.sqrt_pos.mpr hs) 3)]
    have hP : (1 / 2 : ℝ) ^ 3 ≤ (Real.sqrt s) ^ 3 :=
      pow_le_pow_left₀ (by norm_num) hSqrt _
    nlinarith only [mul_le_mul_of_nonneg_left hP hH]
  have hCharge : ENNReal.ofReal (Real.exp (μ * s)) ≤ ENNReal.ofReal (Real.exp (2 * M)) := by
    apply ENNReal.ofReal_le_ofReal
    apply Real.exp_le_exp.mpr
    have h := mul_le_mul_of_nonneg_left hsHi hμ
    linarith only [h, hμK]
  have hB : ENNReal.ofReal (Real.exp (μ * s)) *
      freeTorusHeatKernel b.side s 0 0 ≤ ENNReal.ofReal B :=
    (mul_le_mul' hCharge hReturn).trans_eq (ENNReal.ofReal_mul hG₀).symm
  refine ⟨t, hLo, hHi, ?_⟩
  exact boundedColdRepulsiveGaussianSmoothing_allSectors b v T p hL hw hwc hw₀ hwC μ hB hCharge

set_option maxHeartbeats 2800000 in
/-- The bounded repulsive physical cut has a uniform summed essential
supremum on a balanced coarse list. The local count input is the same
weighted mesh-cell estimate as in the attractive pressure argument. -/
theorem exists_boundedColdRepulsive_sum_essSup_le_of_coarse
    (M : ℝ) {D e : ℝ} (hD : 0 ≤ D) (he : 0 ≤ e) (overlap : ℕ) :
    ∃ A : ℝ, 0 ≤ A ∧
      ∀ (b : Box) (v : BoundedRepulsion) (T : Temperature) {m : ℕ} [NeZero m] {K u : ℝ},
      1 ≤ K → K ^ 2 ≤ T.val⁻¹ → 4 * K < b.side.val →
      K ≤ torusMeshWidth b.side m → torusMeshWidth b.side m ≤ 4 * K →
      0 < u → u * K ^ 2 = 1 →
      ∀ μ : ℝ, 0 ≤ μ → μ * K ^ 2 ≤ M →
      ∀ {w : Torus b.side → ℝ}, Measurable w → (∀ᵐ x ∂volume, ContinuousAt w x) →
      (∀ x, 0 ≤ w x) → ∀ {C : ℝ}, (∀ x, w x ≤ C) →
      ∀ {I : Type*} [Fintype I] (home : I → Fin 3 → Fin m) (probe : I → Set (Torus b.side)),
      (∀ i, MeasurableSet (probe i)) →
      (∀ i x, x ∈ probe i → torusDistance b.side (torusMeshCenter b.side (home i)) x ≤ 6 * torusMeshWidth b.side m) →
      (∀ c, ((Finset.univ : Finset I).filter (fun i ↦ home i = c)).card ≤ overlap) →
      (∀ j : Fin (b.particles + 1), canonicalFreeEnergy b (.bounded v) T - μ * ((b.particles : ℝ) - j.val) ≤
        canonicalFreeEnergy (b.withParticles j) (.bounded v) T) →
      (b.density * ∫ x, w x) + T.val * Real.exp (-1) ≤ e * (Fintype.card I : ℝ) * K →
      let q := staticFieldSectorWeight b (.bounded v) T w (-1) μ
      let E := staticFieldSectorExcess b (.bounded v) T w (-1) μ
      let ρ (j : Fin (b.particles + 1)) (x : Torus b.side) :=
        ENNReal.ofReal (q j) * canonicalStaticFieldCutOneBodyDensity (b.withParticles j) (.bounded v) T w (-1) x
      (∀ (j : Fin (b.particles + 1)) (s : Finset (Fin 3 → Fin m)), s.card ≤ Fintype.card I →
        (∑ c ∈ s, ∫⁻ y in torusMeshCell b.side c, ρ j y) ≤
          (s.card : ℝ≥0∞) * ENNReal.ofReal (D * torusMeshWidth b.side m ^ 3) +
            ENNReal.ofReal (D * (q j * E j / u))) →
      ∀ j, (∑ i, essSup (ρ j) ((volume : Measure (Torus b.side)).restrict (probe i))) ≤
        (Fintype.card I : ℝ≥0∞) * ENNReal.ofReal A := by
  obtain ⟨B, G, hB, hG, hSmooth⟩ := exists_boundedColdRepulsiveGaussianSmoothing_of_charge M
  obtain ⟨L, hL, hEss⟩ := exists_sparseField_sum_freeHeat_essSup_le (κ := 8) (by norm_num)
  let A := B + 2 * G * L * D * (1 + (overlap : ℝ) * e)
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  refine ⟨A, hA, ?_⟩
  intro b v T m hm K u hK hLong hSide hWidth hWidth' hu huK μ hμ hμK w hw hwc hw₀ C hwC
    I _ home probe hProbe hGeom hOverlap hSupport hCost q E ρ hCoarse j
  let a := Interaction.bounded v
  let d := torusMeshWidth b.side m
  let h := (Fintype.card I : ℝ)
  have hd : 0 < d := (zero_lt_one.trans_le hK).trans_le hWidth
  have hh : 0 ≤ h := Nat.cast_nonneg _
  have hK₀ : 0 < K := zero_lt_one.trans_le hK
  obtain ⟨t, htLo, htHi, htSmooth⟩ := hSmooth b v T hK hLong hSide μ hμ hμK hw hwc hw₀ hwC
  have ht : 0 < t := (div_pos (sq_pos_of_pos hK₀) (by norm_num : (0 : ℝ) < 4)).trans_le htLo
  have htSide : t ≤ b.side.val ^ 2 := htHi.trans (pow_le_pow_left₀ hK₀.le (by linarith only [hSide, hK]) 2)
  have hSqrtLo : K / 2 ≤ Real.sqrt t := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ K / 2)]
    exact Real.sqrt_le_sqrt (by linarith only [htLo, show (K / 2) ^ 2 = K ^ 2 / 4 by ring])
  have hSqrtHi : Real.sqrt t ≤ K := (Real.sqrt_le_sqrt htHi).trans_eq (Real.sqrt_sq hK₀.le)
  have htSqrtLo : d / 8 ≤ Real.sqrt t := by linarith only [hWidth', hSqrtLo]
  have htSqrtHi : Real.sqrt t ≤ 8 * d := by linarith only [hSqrtHi, hWidth, hK]
  obtain ⟨bath, hBath⟩ := htSmooth j
  have hρ (i : Fin (b.particles + 1)) : Measurable (ρ i) :=
    (Finset.measurable_fun_sum _ fun k _ ↦
      ((measurable_canonicalStaticFieldCutConfigurationDensity (b.withParticles i) a T hw (-1)).comp
        (splitRootConfiguration (b.withParticles i) k).symm.measurable).lintegral_prod_right').const_mul _
  have hCostBound (i : Fin (b.particles + 1)) : q i * E i ≤ e * h * K := by
    have hAbs (x : Torus b.side) : |w x| ≤ C := (abs_of_nonneg (hw₀ x)).trans_le (hwC x)
    exact ((staticFieldSectorWeight_mul_excess_le_density b a T hw hAbs zero_le_one hw₀ μ i
      (boundedPartitionFunction_pos b v T) hSupport).trans (by rwa [one_mul]))
  have hScale : u * K ^ 3 = K := by rw [pow_succ, ← mul_assoc, huK, one_mul]
  have hEnergyBound (i : Fin (b.particles + 1)) : D * (q i * E i / u) ≤ D * (e * h * d ^ 3) := by
    refine mul_le_mul_of_nonneg_left ((div_le_iff₀ hu).mpr ?_) hD
    have hComp := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hK₀.le hWidth 3) (mul_nonneg (mul_nonneg he hh) hu.le)
    have hEq : e * h * K = (e * h * u) * K ^ 3 := by rw [mul_assoc (e * h) u, hScale]
    rw [show e * h * d ^ 3 * u = (e * h * u) * d ^ 3 by ring]
    exact (hCostBound i).trans (hEq.trans_le hComp)
  let U := ENNReal.ofReal (D * d ^ 3)
  let V := ENNReal.ofReal (D * (e * h * d ^ 3))
  have hEst := hEss b.side ht htSide htSqrtLo htSqrtHi volume home probe hProbe (ρ j) (fun k ↦ ρ (bath k))
    (fun k ↦ hρ (bath k)) overlap U (ENNReal.ofReal B) (ENNReal.ofReal G) (fun _ ↦ V)
    hGeom (fun i ↦ (Measure.absolutelyContinuous_of_le Measure.restrict_le_self).ae_le hBath) hOverlap
    (fun k s hs ↦ (hCoarse (bath k) s hs).trans (add_le_add le_rfl (ENNReal.ofReal_le_ofReal (hEnergyBound (bath k)))))
  refine hEst.trans_eq ?_
  change (Fintype.card I : ℝ≥0∞) * ENNReal.ofReal B + ENNReal.ofReal G * ENNReal.ofReal (L / d ^ 3) *
    (∑ k : Fin 2, ((Fintype.card I : ℝ≥0∞) * U + (overlap : ℝ≥0∞) * V)) = _
  simp only [Fin.sum_univ_two]
  rw [← ENNReal.ofReal_natCast (Fintype.card I), ← ENNReal.ofReal_natCast overlap]
  have hO : 0 ≤ (overlap : ℝ) := Nat.cast_nonneg _
  dsimp only [U, V, A]
  change ENNReal.ofReal h * ENNReal.ofReal B +
    ENNReal.ofReal G * ENNReal.ofReal (L / d ^ 3) *
      (ENNReal.ofReal h * ENNReal.ofReal (D * d ^ 3) + ENNReal.ofReal (overlap : ℝ) * ENNReal.ofReal (D * (e * h * d ^ 3)) +
       (ENNReal.ofReal h * ENNReal.ofReal (D * d ^ 3) + ENNReal.ofReal (overlap : ℝ) * ENNReal.ofReal (D * (e * h * d ^ 3)))) =
    ENNReal.ofReal h * ENNReal.ofReal (B + 2 * G * L * D * (1 + (overlap : ℝ) * e))
  simp_rw [← ENNReal.ofReal_mul hh, ← ENNReal.ofReal_mul hG, ← ENNReal.ofReal_mul hO]
  repeat' rw [← ENNReal.ofReal_add (by positivity : 0 ≤ h * (D * d ^ 3))
    (by positivity : 0 ≤ (overlap : ℝ) * (D * (e * h * d ^ 3)))]
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_mul (by positivity : 0 ≤ G * (L / d ^ 3)),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  field_simp [hd.ne']
  ring

end
end BoseEinstein
