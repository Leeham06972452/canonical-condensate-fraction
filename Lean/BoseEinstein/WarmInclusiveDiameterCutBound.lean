import BoseEinstein.WarmInclusiveDiameterSpliceSum
import BoseEinstein.SparseFieldTimeCut

/-! # The inclusive diameter coefficient from a canonical bath cut moment -/

namespace BoseEinstein

open MeasureTheory Set MarkedSegment
open scoped Classical ENNReal

noncomputable section

private theorem sum_embedding_cut_halfWeight_le (b : Box) (v : Interaction) (T : Temperature)
    (ψ : Torus b.side → ℝ) (hψ : Measurable ψ) (hψ₀ : ∀ x, 0 ≤ ψ x) (n : ℕ) :
    (∑ e : Fin n ↪ Fin b.particles,
      ∫⁻ x : Configuration b, ∏ i, ENNReal.ofReal (ψ (x (e i)) / 2) ∂canonicalCutLaw b v T) ≤
      (2 : ℝ≥0∞)⁻¹ ^ n * (n.factorial : ℝ≥0∞) *
        ∫⁻ x, ENNReal.ofReal (Real.exp (cutFieldSum b ψ x)) ∂canonicalCutLaw b v T := by
  let w (x : Configuration b) (i : Fin b.particles) := ENNReal.ofReal (ψ (x i))
  let H (x : Configuration b) := ENNReal.ofReal (Real.exp (cutFieldSum b ψ x))
  have hH : Measurable H :=
    (Real.continuous_exp.measurable.comp (Finset.measurable_fun_sum _ fun i _ ↦
      hψ.comp (measurable_pi_apply i))).ennreal_ofReal
  have hM (e : Fin n ↪ Fin b.particles) : Measurable (fun x : Configuration b ↦
      ∏ i, ENNReal.ofReal (ψ (x (e i)) / 2)) :=
    Finset.measurable_fun_prod _ fun i _ ↦ ((hψ.comp (measurable_pi_apply (e i))).div_const _).ennreal_ofReal
  rw [← lintegral_finsetSum (μ := canonicalCutLaw b v T) Finset.univ
    (f := fun (e : Fin n ↪ Fin b.particles) (x : Configuration b) ↦ ∏ i, ENNReal.ofReal (ψ (x (e i)) / 2))
    (fun e _ ↦ hM e), ← lintegral_const_mul _ hH]
  apply lintegral_mono
  intro x
  have hProd (e : Fin n ↪ Fin b.particles) :
      (∏ i, ENNReal.ofReal (ψ (x (e i)) / 2)) = (2 : ℝ≥0∞)⁻¹ ^ n * ∏ i, w x (e i) := by
    have hTerm (i : Fin n) : ENNReal.ofReal (ψ (x (e i)) / 2) = (2 : ℝ≥0∞)⁻¹ * w x (e i) := by
      rw [ENNReal.ofReal_div_of_pos (show (0 : ℝ) < 2 by norm_num), ENNReal.ofReal_ofNat,
        div_eq_mul_inv, mul_comm]
    simp_rw [hTerm, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  simp_rw [hProd]
  rw [← Finset.mul_sum]
  have hOrders := sum_unorderedFunction_eq_factorial n (fun S : Finset (Fin b.particles) ↦ ∏ i ∈ S, w x i)
  simp only [Finset.prod_map] at hOrders
  rw [hOrders, mul_assoc]
  apply mul_le_mul' le_rfl
  have hAll : (∑ S ∈ (Finset.univ : Finset (Fin b.particles)).powersetCard n, ∏ i ∈ S, w x i) ≤
      ∏ i, (1 + w x i) := by
    rw [Finset.prod_one_add]
    exact Finset.sum_le_sum_of_subset (fun _ hS ↦
      Finset.mem_powerset.mpr (Finset.mem_powersetCard.mp hS).1)
  exact mul_le_mul' le_rfl
    (hAll.trans (prod_one_add_ofReal_le_exp_sum (fun i ↦ ψ (x i)) (fun i ↦ hψ₀ (x i))))

set_option maxHeartbeats 2400000 in
/-- The exact canonical coefficient has one inverse-two factor for each
removed window when the free row and column masses are bounded by half the
field used in the canonical bath cut moment. -/
theorem lintegral_wholePeriodDiameterCoefficient_le_cutMoment
    (b : Box) (v : Interaction) (T : Temperature) (hZ : 0 < interactionPartitionFunction b v T)
    {A : Set (Torus b.side)} (hA : MeasurableSet A) {Q k : ℕ} (hPQ : halfPieces k ≤ Q) (R : ℝ)
    (α : Icc (0 : ℝ) 1) (n : ℕ) (hN : n * halfPieces k ≤ b.particles)
    (ψ : Torus b.side → ℝ) (hψ : Measurable ψ) (hψ₀ : ∀ x, 0 ≤ ψ x) :
    let B := b.withParticles (b.particles - n * halfPieces k)
    let K := wholePeriodCenteredPinMass b.side T k A R α
    0 < interactionPartitionFunction B v T →
    (∀ x, (∫⁻ y, K x y) ≤ ENNReal.ofReal (ψ x / 2)) →
    (∀ y, (∫⁻ x, K x y) ≤ ENNReal.ofReal (ψ y / 2)) →
    (∫⁻ p, ∑ S ∈ admissibleCollections p.1 (halfPieces k + 1) (k + 1)
        (canonicalTerminalLargeDiameterLabels b T A Q k R p) n,
      ∏ _i ∈ S, (unitInterval.toNNReal α : ℝ≥0∞) ∂canonicalLoopMeasure b v T) ≤
      (2 : ℝ≥0∞)⁻¹ ^ n *
        ((ENNReal.ofReal (interactionPartitionFunction B v T) / ENNReal.ofReal (interactionPartitionFunction b v T)) *
          ∫⁻ x, ENNReal.ofReal (Real.exp (cutFieldSum B ψ x)) ∂canonicalCutLaw B v T) := by
  intro B K hBath hRow hCol
  let Nf := (b.particles.factorial : ℝ≥0∞)
  let Bf := (B.particles.factorial : ℝ≥0∞)
  let Df := (b.particles.descFactorial (n * halfPieces k) : ℝ≥0∞)
  let nf := (n.factorial : ℝ≥0∞)
  let Z := ENNReal.ofReal (interactionPartitionFunction b v T)
  let Y := ENNReal.ofReal (interactionPartitionFunction B v T)
  let M := ∫⁻ x, ENNReal.ofReal (Real.exp (cutFieldSum B ψ x)) ∂canonicalCutLaw B v T
  let I := ∫⁻ p, ∑ S ∈ admissibleCollections p.1 (halfPieces k + 1) (k + 1)
        (canonicalTerminalLargeDiameterLabels b T A Q k R p) n,
      ∏ _i ∈ S, (unitInterval.toNNReal α : ℝ≥0∞) ∂canonicalLoopMeasure b v T
  let c := (2 : ℝ≥0∞)⁻¹ ^ n
  have hSplice := factorial_partition_mul_wholePeriodDiameterCoefficient_le_bathSplice b v T hZ hA hPQ R α n
  have hK : Measurable (Function.uncurry K) := measurable_wholePeriodCenteredPinMass b.side T k hA R α
  have hψ' : Measurable (fun x ↦ ENNReal.ofReal (ψ x / 2)) := (hψ.div_const _).ennreal_ofReal
  let J (e : Fin n ↪ Fin B.particles) :=
    ∫⁻ x : Configuration B, ∏ i, ENNReal.ofReal (ψ (x (e i)) / 2) ∂canonicalCutLaw B v T
  have hSum :
      (∑ e : Fin n ↪ Fin B.particles, ∑ σ : Equiv.Perm (Fin B.particles),
          wholePeriodOpenBathSplice B v T e σ (Function.uncurry K)) ≤ Bf * Y * (c * nf * M) := by
    calc
      _ ≤ ∑ e, Bf * Y * J e := by
        apply Finset.sum_le_sum
        intro e _
        have hE := sum_wholePeriodOpenBathSplice_le_cut B v T hBath e hK hψ' hψ' hRow hCol
        change _ ≤ Bf * Y * ((2 : ℝ≥0∞)⁻¹ * J e + (2 : ℝ≥0∞)⁻¹ * J e) at hE
        rw [← add_mul, ENNReal.inv_two_add_inv_two, one_mul] at hE
        exact hE
      _ ≤ _ := by
        rw [← Finset.mul_sum]
        exact mul_le_mul' le_rfl (sum_embedding_cut_halfWeight_le B v T ψ hψ hψ₀ n)
  have hDf : Bf * Df = Nf := by
    change ((b.particles - n * halfPieces k).factorial : ℝ≥0∞) *
      (b.particles.descFactorial (n * halfPieces k) : ℝ≥0∞) = (b.particles.factorial : ℝ≥0∞)
    exact_mod_cast Nat.factorial_mul_descFactorial hN
  have hBound : (Nf * nf) * (Z * I) ≤ (Nf * nf) * (c * (Y * M)) := by
    calc
      _ = Nf * Z * (nf * I) := by ac_rfl
      _ ≤ Df * (Bf * Y * (c * nf * M)) := hSplice.trans (mul_le_mul' le_rfl hSum)
      _ = (Nf * nf) * (c * (Y * M)) := by rw [← hDf]; ac_rfl
  have hFacNZ : Nf * nf ≠ 0 := mul_ne_zero (by dsimp [Nf]; exact_mod_cast Nat.factorial_ne_zero b.particles)
    (by dsimp [nf]; exact_mod_cast Nat.factorial_ne_zero n)
  have hFacTop : Nf * nf ≠ ∞ := ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (ENNReal.natCast_ne_top _)
  have hCancel (x : ℝ≥0∞) : (Nf * nf)⁻¹ * ((Nf * nf) * x) = x := by
    rw [← mul_assoc, ENNReal.inv_mul_cancel hFacNZ hFacTop, one_mul]
  have h : Z * I ≤ c * (Y * M) := by
    simpa only [hCancel] using mul_le_mul' (le_refl (Nf * nf)⁻¹) hBound
  have h' := mul_le_mul' (le_refl Z⁻¹) h
  rw [← mul_assoc, ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hZ).ne' ENNReal.ofReal_ne_top, one_mul] at h'
  change I ≤ c * (Y / Z * M)
  exact h'.trans_eq (by rw [div_eq_mul_inv]; ac_rfl)

/-- The actual coefficient in the exponential form used by the joint
short-eligible mark bound. -/
theorem lintegral_wholePeriodDiameterCoefficient_le_exp_cost
    (b : Box) (v : Interaction) (T : Temperature) (hZ : 0 < interactionPartitionFunction b v T)
    {A : Set (Torus b.side)} (hA : MeasurableSet A) {Q k : ℕ} (hPQ : halfPieces k ≤ Q) (R : ℝ)
    (α : Icc (0 : ℝ) 1) (n : ℕ) (hN : n * halfPieces k ≤ b.particles)
    (ψ : Torus b.side → ℝ) (hψ : Measurable ψ) (hψ₀ : ∀ x, 0 ≤ ψ x) (cost : ℝ) :
    let B := b.withParticles (b.particles - n * halfPieces k)
    let K := wholePeriodCenteredPinMass b.side T k A R α
    0 < interactionPartitionFunction B v T →
    (∀ x, (∫⁻ y, K x y) ≤ ENNReal.ofReal (ψ x / 2)) →
    (∀ y, (∫⁻ x, K x y) ≤ ENNReal.ofReal (ψ y / 2)) →
    (ENNReal.ofReal (interactionPartitionFunction B v T) / ENNReal.ofReal (interactionPartitionFunction b v T)) *
        (∫⁻ x, ENNReal.ofReal (Real.exp (cutFieldSum B ψ x)) ∂canonicalCutLaw B v T) ≤
      ENNReal.ofReal (Real.exp cost) →
    (∫⁻ p, ∑ S ∈ admissibleCollections p.1 (halfPieces k + 1) (k + 1)
        (canonicalTerminalLargeDiameterLabels b T A Q k R p) n,
      ∏ _i ∈ S, (unitInterval.toNNReal α : ℝ≥0∞) ∂canonicalLoopMeasure b v T) ≤
      ENNReal.ofReal (Real.exp (cost - (n : ℝ) * Real.log 2)) := by
  intro B K hBath hRow hCol hCut
  refine (lintegral_wholePeriodDiameterCoefficient_le_cutMoment b v T hZ hA hPQ R α n hN
    ψ hψ hψ₀ hBath hRow hCol).trans ((mul_le_mul' le_rfl hCut).trans_eq ?_)
  rw [Real.exp_sub, Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2),
    ENNReal.ofReal_div_of_pos (pow_pos (by norm_num) n), ENNReal.ofReal_pow (by norm_num),
    ENNReal.ofReal_ofNat, div_eq_mul_inv, ENNReal.inv_pow, mul_comm]

end
end BoseEinstein
