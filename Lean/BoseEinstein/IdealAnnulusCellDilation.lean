import BoseEinstein.IdealAnnulusCellTensor
import BoseEinstein.IdealAnnulusGridCells
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Scaling and packing physical cell trials

A translating dilation preserves the squared position norm after normalization
and scales the squared Cartesian derivative norms by the inverse length squared.
-/

namespace BoseEinstein

open Filter MeasureTheory Set
open scoped BigOperators Topology

noncomputable section

local notation "smoothOrder" => ((⊤ : ℕ∞) : WithTop ℕ∞)

/-- A wave translated by a configuration (a) and dilated by the length unit (d). -/
def rescaleCellWave {E : Type*} [AddCommGroup E] [Module ℝ E] (a : E) (d : ℝ) (D : ℕ)
    (F : E → ℝ) (x : E) : ℝ :=
  (Real.sqrt (d ^ D))⁻¹ * F (d⁻¹ • (x - a))

section NormedSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem contDiff_rescaleCellWave (a : E) (d : ℝ) (D : ℕ) {F : E → ℝ}
    (hF : ContDiff ℝ smoothOrder F) : ContDiff ℝ smoothOrder (rescaleCellWave a d D F) :=
  contDiff_const.mul (hF.comp (contDiff_const.smul (contDiff_id.sub contDiff_const)))

theorem fderiv_rescaleCellWave (a : E) (d : ℝ) (D : ℕ) {F : E → ℝ}
    (hF : Differentiable ℝ F) (x e : E) :
    fderiv ℝ (rescaleCellWave a d D F) x e =
      ((Real.sqrt (d ^ D))⁻¹ * d⁻¹) * fderiv ℝ F (d⁻¹ • (x - a)) e := by
  have harg : HasFDerivAt (fun z : E ↦ d⁻¹ • (z - a))
      (d⁻¹ • ContinuousLinearMap.id ℝ E) x :=
    ((hasFDerivAt_id x).sub_const a).const_smul d⁻¹
  have h := ((hF (d⁻¹ • (x - a))).hasFDerivAt.comp x harg).const_smul (Real.sqrt (d ^ D))⁻¹
  change fderiv ℝ ((Real.sqrt (d ^ D))⁻¹ • (F ∘ fun z ↦ d⁻¹ • (z - a))) x e = _
  rw [h.fderiv]
  simp only [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
    map_smul, smul_eq_mul, mul_assoc]

variable [MeasureSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
  [Measure.IsAddHaarMeasure (volume : Measure E)]

private theorem integral_comp_cellDilation (a : E) {d : ℝ} (hd : 0 < d) (F : E → ℝ) :
    (∫ x, F (d⁻¹ • (x - a))) = d ^ Module.finrank ℝ E * ∫ x, F x := by
  simpa only [sub_eq_add_neg, smul_eq_mul] using
    ((integral_add_right_eq_self (fun x ↦ F (d⁻¹ • x)) (-a)).trans
      (Measure.integral_comp_inv_smul_of_nonneg volume F hd.le))

theorem integral_rescaleCellWave_sq (a : E) {d : ℝ} (hd : 0 < d) (F : E → ℝ) :
    (∫ x, rescaleCellWave a d (Module.finrank ℝ E) F x ^ 2) = ∫ x, F x ^ 2 := by
  have hp : 0 < d ^ Module.finrank ℝ E := pow_pos hd _
  simp only [rescaleCellWave, mul_pow, inv_pow, Real.sq_sqrt hp.le, integral_const_mul]
  rw [integral_comp_cellDilation a hd (fun x ↦ F x ^ 2), ← mul_assoc, inv_mul_cancel₀ hp.ne', one_mul]

theorem integral_rescaleCellWave_mul (a : E) {d : ℝ} (hd : 0 < d) (F G : E → ℝ) :
    (∫ x, rescaleCellWave a d (Module.finrank ℝ E) F x * rescaleCellWave a d (Module.finrank ℝ E) G x) =
      ∫ x, F x * G x := by
  let c := (Real.sqrt (d ^ Module.finrank ℝ E))⁻¹
  have hp : 0 < d ^ Module.finrank ℝ E := pow_pos hd _
  have h (x : E) : rescaleCellWave a d (Module.finrank ℝ E) F x * rescaleCellWave a d (Module.finrank ℝ E) G x =
      c ^ 2 * (F (d⁻¹ • (x - a)) * G (d⁻¹ • (x - a))) := by
    dsimp only [rescaleCellWave, c]
    ring
  simp_rw [h, integral_const_mul]
  rw [integral_comp_cellDilation a hd (fun x ↦ F x * G x)]
  dsimp only [c]
  rw [inv_pow, Real.sq_sqrt hp.le, ← mul_assoc, inv_mul_cancel₀ hp.ne', one_mul]

theorem integral_fderiv_rescaleCellWave_sq (a : E) {d : ℝ} (hd : 0 < d) {F : E → ℝ}
    (hF : Differentiable ℝ F) (e : E) :
    (∫ x, fderiv ℝ (rescaleCellWave a d (Module.finrank ℝ E) F) x e ^ 2) =
      (d ^ 2)⁻¹ * ∫ x, fderiv ℝ F x e ^ 2 := by
  have hp : 0 < d ^ Module.finrank ℝ E := pow_pos hd _
  simp only [fderiv_rescaleCellWave a d _ hF, mul_pow, inv_pow, Real.sq_sqrt hp.le, integral_const_mul]
  rw [integral_comp_cellDilation a hd (fun x ↦ fderiv ℝ F x e ^ 2)]
  field_simp [hd.ne', hp.ne']

end NormedSpace

theorem densityLength_inv {ρ : ℝ} (hρ : 0 < ρ) : (densityLength ρ)⁻¹ = ρ ^ (1 / 3 : ℝ) := by
  rw [densityLength, Real.rpow_neg hρ.le, inv_inv]

/-- Strictly more particles than the rescaled volume of one Dirichlet cell
allow a fixed physical gap around it along a dilute sequence. -/
theorem eventually_grid_fits_diluteDirichletCells {ι : Type*} {l : Filter ι}
    {ρ : ι → ℝ} (hρ : ∀ i, 0 < ρ i) (hlim : Tendsto ρ l (𝓝 0))
    (L : SideLength) {n : ℕ} (hn : 0 < n) (hcell : L.val ^ 3 < (n : ℝ))
    (R : ℝ) (hR : 0 ≤ R) :
    ∀ᶠ i in l, ∀ᶠ b in thermodynamic (ρ i), ∃ m : ℕ, 0 < m ∧
      densityLength (ρ i) * L.val + R ≤ b.side.val / (m : ℝ) ∧ b.particles / n + 1 ≤ m ^ 3 := by
  have hi : Tendsto (fun i ↦ (densityLength (ρ i))⁻¹) l (𝓝 0) := by
    simpa only [Function.comp_def, densityLength_inv (hρ _), Real.zero_rpow (by norm_num : (1 / 3 : ℝ) ≠ 0)] using
      (Real.continuousAt_rpow_const 0 (1 / 3) (Or.inr (by norm_num))).tendsto.comp hlim
  have hL : Tendsto (fun i ↦ (L.val + R * (densityLength (ρ i))⁻¹) ^ 3) l (𝓝 (L.val ^ 3)) := by
    simpa only [mul_zero, add_zero] using ((tendsto_const_nhds.add (hi.const_mul R)).pow 3)
  filter_upwards [(tendsto_order.1 hL).2 _ hcell] with i hi
  have hℓ := densityLength_pos (hρ i)
  have hEq : ρ i * (densityLength (ρ i) * L.val + R) ^ 3 = (L.val + R * (densityLength (ρ i))⁻¹) ^ 3 := calc
    ρ i * (densityLength (ρ i) * L.val + R) ^ 3 =
        ρ i * (densityLength (ρ i) * (L.val + R * (densityLength (ρ i))⁻¹)) ^ 3 := by
      congr 2
      field_simp [hℓ.ne']
    _ = (L.val + R * (densityLength (ρ i))⁻¹) ^ 3 := by
      rw [mul_pow, ← mul_assoc, densityLength_cube (hρ i), mul_inv_cancel₀ (hρ i).ne', one_mul]
  exact eventually_grid_fits_canonicalCells (hρ i) hn (add_pos_of_pos_of_nonneg
    (mul_pos hℓ L.property) hR) (hEq.trans_lt hi)

end
end BoseEinstein
