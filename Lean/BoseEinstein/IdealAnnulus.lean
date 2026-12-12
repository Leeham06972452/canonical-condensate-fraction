import BoseEinstein.AnnulusReference
import BoseEinstein.MomentumAnnulus
import BoseEinstein.NormalMomentum

/-!
# The ideal reference on the momentum annulus

The massive grand-canonical reference is a product of geometric laws.
Its restriction to a bounded annulus has the corresponding finite product
law. The annulus stays away from zero momentum, so the second moment is
bounded uniformly in the mass and in the box at fixed inverse-temperature
and annulus margins.
-/

namespace BoseEinstein

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators

noncomputable section

/-- The finite set of modes in the closed momentum annulus. -/
def annulusModes (L : SideLength) (r R : ℝ) : Finset Mode := by
  classical
  exact (momentumCube L R).filter fun k ↦ r ≤ momentumNorm L k ∧ momentumNorm L k ≤ R

@[simp] theorem mem_annulusModes (L : SideLength) (r R : ℝ) (k : Mode) :
    k ∈ annulusModes L r R ↔ r ≤ momentumNorm L k ∧ momentumNorm L k ≤ R := by
  classical
  rw [annulusModes, Finset.mem_filter]
  exact ⟨And.right, fun h ↦ ⟨mem_momentumCube_of_momentumNorm_le L k h.2, h⟩⟩

theorem annulusModes_card_le (L : SideLength) (r R : ℝ) (h : 1 ≤ momentumRadius L R) :
    ((annulusModes L r R).card : ℝ) ≤ (5 * momentumRadius L R) ^ 3 := by
  apply le_trans _ (momentumCube_card_le L h)
  exact_mod_cast Finset.card_filter_le _ _

/-- Counting the measured modes in the annulus is summing the restricted
occupation vector. -/
theorem Occupation.annulusCount_eq_sum_modes {N : ℕ} (n : Occupation N) (L : SideLength)
    (r R : ℝ) : n.annulusCount L r R = ∑ k ∈ annulusModes L r R, n.counts k := by
  classical
  rw [Occupation.annulusCount, Finsupp.sum, ← Finset.sum_filter]
  apply Finset.sum_subset
  · intro k hk
    exact (mem_annulusModes _ _ _ _).2 (Finset.mem_filter.1 hk).2
  · intro k hk hnot
    exact Finsupp.notMem_support_iff.1 (fun h ↦
      hnot (Finset.mem_filter.2 ⟨h, (mem_annulusModes _ _ _ _).1 hk⟩))

/-- The reference kinetic coefficient in the density-dependent units. -/
def rescaledKineticCoefficient : ℝ := (4 * Real.pi)⁻¹

theorem rescaledKineticCoefficient_pos : 0 < rescaledKineticCoefficient :=
  inv_pos.2 (mul_pos (by norm_num) Real.pi_pos)

/-- The inverse temperature times the massive one-particle energy. -/
def idealModeGap (L : SideLength) (β m : ℝ) (k : Mode) : ℝ :=
  β * (rescaledKineticCoefficient * momentumNorm L k ^ 2 + m)

theorem idealModeGap_nonneg (L : SideLength) {β m : ℝ} (hβ : 0 ≤ β) (hm : 0 ≤ m) (k : Mode) :
    0 ≤ idealModeGap L β m k :=
  mul_nonneg hβ (add_nonneg (mul_nonneg rescaledKineticCoefficient_pos.le (sq_nonneg _)) hm)

theorem idealModeGap_lower (L : SideLength) {β₀ β m r : ℝ} (hβ₀ : 0 ≤ β₀) (hβ : β₀ ≤ β)
    (hm : 0 ≤ m) (hr : 0 ≤ r) {k : Mode} (hk : r ≤ momentumNorm L k) :
    β₀ * (rescaledKineticCoefficient * r ^ 2) ≤ idealModeGap L β m k := by
  have hsq := pow_le_pow_left₀ hr hk 2
  have hc := rescaledKineticCoefficient_pos.le
  calc
    _ ≤ β₀ * (rescaledKineticCoefficient * momentumNorm L k ^ 2) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsq hc) hβ₀
    _ ≤ β * (rescaledKineticCoefficient * momentumNorm L k ^ 2) :=
      mul_le_mul_of_nonneg_right hβ (mul_nonneg hc (sq_nonneg _))
    _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hm) (hβ₀.trans hβ)

/-- The geometric success probability for energy gap `a`. The failure
probability is the one-particle Boltzmann factor. -/
def idealGeometricSuccess (a : ℝ) (ha : 0 ≤ a) : unitInterval :=
  ⟨1 - Real.exp (-a), sub_nonneg.2 (Real.exp_le_one_iff.2 (neg_nonpos.2 ha)),
    sub_le_self _ (Real.exp_nonneg _)⟩

theorem idealGeometricSuccess_ne_zero {a : ℝ} (ha : 0 < a) :
    idealGeometricSuccess a ha.le ≠ 0 := by
  intro heq
  have hv := congrArg Subtype.val heq
  change 1 - Real.exp (-a) = 0 at hv
  have hlt := Real.exp_lt_one_iff.2 (neg_neg_of_pos ha)
  linarith

/-- The mean occupation as a function of the dimensionless mode energy. -/
def boseOccupation (a : ℝ) : ℝ := (Real.exp a - 1)⁻¹

theorem idealGeometricSuccess_mean {a : ℝ} (ha : 0 ≤ a) :
    (1 - (idealGeometricSuccess a ha : ℝ)) / (idealGeometricSuccess a ha : ℝ) =
      boseOccupation a := by
  change (1 - (1 - Real.exp (-a))) / (1 - Real.exp (-a)) = (Real.exp a - 1)⁻¹
  rw [sub_sub_cancel, Real.exp_neg]
  have he : Real.exp a ≠ 0 := (Real.exp_pos _).ne'
  rw [show 1 - (Real.exp a)⁻¹ = (Real.exp a - 1) / Real.exp a by field_simp]
  rw [div_eq_mul_inv, inv_div]
  simp only [div_eq_mul_inv]
  rw [← mul_assoc, inv_mul_cancel₀ he, one_mul]

/-- The massive ideal reference on all mode occupation coordinates. -/
def massiveIdealReference (L : SideLength) {β m : ℝ} (hβ : 0 ≤ β) (hm : 0 ≤ m) :
    Measure (Mode → ℕ) :=
  Measure.infinitePi (fun k ↦ geometricMeasure
    (idealGeometricSuccess (idealModeGap L β m k) (idealModeGap_nonneg L hβ hm k)))

instance (L : SideLength) {β m : ℝ} (hβ : 0 ≤ β) (hm : 0 ≤ m) :
    IsProbabilityMeasure (massiveIdealReference L hβ hm) := by
  unfold massiveIdealReference
  infer_instance

/-- The finite ideal marginal used for the annular measurement. -/
def idealAnnulusReference (L : SideLength) {β m : ℝ} (hβ : 0 ≤ β) (hm : 0 ≤ m)
    (r R : ℝ) : Measure (↥(annulusModes L r R) → ℕ) :=
  Measure.pi (fun k : annulusModes L r R ↦ geometricMeasure
    (idealGeometricSuccess (idealModeGap L β m k.val) (idealModeGap_nonneg L hβ hm k.val)))

instance (L : SideLength) {β m : ℝ} (hβ : 0 ≤ β) (hm : 0 ≤ m) (r R : ℝ) :
    IsProbabilityMeasure (idealAnnulusReference L hβ hm r R) := by
  unfold idealAnnulusReference
  infer_instance

theorem massiveIdealReference_annulus_marginal (L : SideLength) {β m : ℝ} (hβ : 0 ≤ β)
    (hm : 0 ≤ m) (r R : ℝ) :
    (massiveIdealReference L hβ hm).map (annulusModes L r R).restrict =
      idealAnnulusReference L hβ hm r R :=
  Measure.infinitePi_map_restrict (fun k : Mode ↦ geometricMeasure
    (idealGeometricSuccess (idealModeGap L β m k) (idealModeGap_nonneg L hβ hm k)))

/-- The expected count corresponding to the annular geometric marginal. -/
def idealAnnulusMeanCount (L : SideLength) (β m r R : ℝ) : ℝ :=
  ∑ k ∈ annulusModes L r R, boseOccupation (idealModeGap L β m k)

theorem idealAnnulusReference_mean (L : SideLength) {β m r R : ℝ}
    (hβ : 0 < β) (hm : 0 ≤ m) (hr : 0 < r) :
    (∫ n, ∑ k : annulusModes L r R, (n k : ℝ) ∂idealAnnulusReference L hβ.le hm r R) =
      idealAnnulusMeanCount L β m r R := by
  classical
  let A := annulusModes L r R
  let p (k : A) := idealGeometricSuccess (idealModeGap L β m k.val)
    (idealModeGap_nonneg L hβ.le hm k.val)
  let μ (k : A) := geometricMeasure (p k)
  have hpos (k : A) : 0 < idealModeGap L β m k.val :=
    (mul_pos hβ (mul_pos rescaledKineticCoefficient_pos (sq_pos_of_pos hr))).trans_le
      (idealModeGap_lower L hβ.le le_rfl hm hr.le ((mem_annulusModes _ _ _ _).1 k.property).1)
  have hne (k : A) : p k ≠ 0 := idealGeometricSuccess_ne_zero (hpos k)
  change (∫ n, ∑ k : A, (n k : ℝ) ∂Measure.pi μ) = _
  have hI (k : A) : Integrable (fun n : A → ℕ ↦ (n k : ℝ)) (Measure.pi μ) :=
    (measurePreserving_eval μ k).integrable_comp_of_integrable (geometric_integrable_count (hne k))
  rw [integral_finsetSum Finset.univ (fun k _ ↦ hI k)]
  unfold idealAnnulusMeanCount
  rw [← Finset.sum_coe_sort (annulusModes L r R)]
  apply Finset.sum_congr rfl
  intro k _
  have hP := measurePreserving_eval μ k
  calc
    _ = ∫ n : ℕ, (n : ℝ) ∂(Measure.pi μ).map (Function.eval k) :=
      (integral_map hP.measurable.aemeasurable
        (Measurable.of_discrete : Measurable (fun n : ℕ ↦ (n : ℝ))).aestronglyMeasurable).symm
    _ = _ := by
      rw [hP.map_eq, show μ k = geometricMeasure (p k) from rfl, geometric_count_mean (hne k)]
      exact idealGeometricSuccess_mean (idealModeGap_nonneg L hβ.le hm k.val)

private theorem geometric_secondMoment_le {p : unitInterval} {p₀ : ℝ}
    (h₀ : 0 < p₀) (h : p₀ ≤ (p : ℝ)) :
    (1 - (p : ℝ)) * (2 - (p : ℝ)) / (p : ℝ) ^ 2 ≤ 2 / p₀ ^ 2 := by
  have hp₀ : 0 ≤ (p : ℝ) := p.property.1
  have hp₁ : (p : ℝ) ≤ 1 := p.property.2
  have hnum : (1 - (p : ℝ)) * (2 - (p : ℝ)) ≤ 2 := by
    calc
      _ ≤ (1 : ℝ) * 2 := mul_le_mul (by linarith) (by linarith) (by linarith) (by norm_num)
      _ = _ := one_mul _
  exact (div_le_div_of_nonneg_right hnum (sq_nonneg _)).trans
    (div_le_div_of_nonneg_left (by norm_num) (sq_pos_of_pos h₀) (pow_le_pow_left₀ h₀.le h 2))

/-- A fixed deficit per unit volume below the ideal mean has exponentially
small probability, uniformly in the nonnegative mass. -/
theorem idealAnnulusReference_exp_lower_tail {β₀ r R δ : ℝ}
    (hβ₀ : 0 < β₀) (hr : 0 < r) (hR : 0 < R) (hδ : 0 < δ) :
    ∃ c > 0, ∀ (L : SideLength) {β m : ℝ} (hβ : β₀ ≤ β) (hm : 0 ≤ m)
      (_ : 1 ≤ momentumRadius L R),
      (idealAnnulusReference L (hβ₀.le.trans hβ) hm r R).real
        {n | (∑ k : annulusModes L r R, (n k : ℝ)) ≤
          idealAnnulusMeanCount L β m r R - δ * L.val ^ 3} ≤
        Real.exp (-c * L.val ^ 3) := by
  let a₀ := β₀ * (rescaledKineticCoefficient * r ^ 2)
  have ha₀ : 0 < a₀ := mul_pos hβ₀ (mul_pos rescaledKineticCoefficient_pos (sq_pos_of_pos hr))
  let p₀ := 1 - Real.exp (-a₀)
  have hp₀ : 0 < p₀ := sub_pos.mpr (Real.exp_lt_one_iff.2 (neg_neg_of_pos ha₀))
  let C := 2 / p₀ ^ 2
  let K := (5 * R / (2 * Real.pi)) ^ 3 * C
  have hK : 0 < K := mul_pos
    (pow_pos (div_pos (mul_pos (by norm_num) hR) (mul_pos (by norm_num) Real.pi_pos)) _)
    (div_pos (by norm_num) (sq_pos_of_pos hp₀))
  refine ⟨δ ^ 2 / (2 * K), div_pos (sq_pos_of_pos hδ) (mul_pos (by norm_num) hK), ?_⟩
  intro L β m hβ hm hrad
  let A := annulusModes L r R
  let p (k : A) := idealGeometricSuccess (idealModeGap L β m k.val)
    (idealModeGap_nonneg L (hβ₀.le.trans hβ) hm k.val)
  have hgap (k : A) : a₀ ≤ idealModeGap L β m k.val :=
    idealModeGap_lower L hβ₀.le hβ hm hr.le ((mem_annulusModes _ _ _ _).1 k.property).1
  have hp (k : A) : p k ≠ 0 := idealGeometricSuccess_ne_zero (ha₀.trans_le (hgap k))
  have hp' (k : A) : p₀ ≤ (p k : ℝ) := by
    change 1 - Real.exp (-a₀) ≤ 1 - Real.exp (-idealModeGap L β m k.val)
    exact sub_le_sub_left (Real.exp_le_exp.2 (neg_le_neg (hgap k))) _
  have hsum : (∑ k : A, (1 - (p k : ℝ)) * (2 - (p k : ℝ)) / (p k : ℝ) ^ 2) ≤ K * L.val ^ 3 := by
    calc
      _ ≤ ∑ _k : A, C := Finset.sum_le_sum fun k _ ↦ geometric_secondMoment_le hp₀ (hp' k)
      _ ≤ (5 * momentumRadius L R) ^ 3 * C := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (annulusModes_card_le L r R hrad) (by positivity)
      _ = _ := by unfold K momentumRadius; ring
  have hmean : (∑ k : A, (1 - (p k : ℝ)) / (p k : ℝ)) = idealAnnulusMeanCount L β m r R := by
    rw [idealAnnulusMeanCount, ← Finset.sum_coe_sort (annulusModes L r R)]
    exact Finset.sum_congr rfl fun k _ ↦ idealGeometricSuccess_mean _
  have hbound := geometricProduct_lower_tail p hp (div_nonneg hδ.le hK.le) (δ * L.val ^ 3)
  rw [hmean] at hbound
  apply hbound.trans (Real.exp_le_exp.2 _)
  calc
    _ ≤ -(δ / K) * (δ * L.val ^ 3) + ((δ / K) ^ 2 / 2) * (K * L.val ^ 3) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left hsum (by positivity))
    _ = _ := by field_simp [hK.ne']; ring

end
end BoseEinstein
