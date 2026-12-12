import BoseEinstein.RootPartialInnerProduct

/-!
# The local annihilation operator in a hard-sphere sector

The one-particle test wave is first restricted to a cell. Pairing it
with the root variable gives an operator on the remaining variables.
Hard-core occupancy controls the factor of the particle number.
-/

namespace BoseEinstein

open MeasureTheory Set Filter
open scoped ENNReal ComplexConjugate

noncomputable section

/-- The test wave extended by zero away from the cell. -/
def cellTestWave (b : Box) (f : Lp ℂ 2 (volume : Measure (Torus b.side)))
    {Q : Set (Torus b.side)} (hQ : MeasurableSet Q) : Lp ℂ 2 (volume : Measure (Torus b.side)) :=
  (MemLp.indicator hQ (Lp.memLp f)).toLp (Q.indicator f)

private theorem cellTestWave_ae (b : Box) (f : Lp ℂ 2 (volume : Measure (Torus b.side)))
    {Q : Set (Torus b.side)} (hQ : MeasurableSet Q) : cellTestWave b f hQ =ᵐ[volume] Q.indicator f :=
  (MemLp.indicator hQ (Lp.memLp f)).coeFn_toLp

private def splitRootL2 (b : Box) (root : Fin b.particles) :
    ConfigurationL2 b →ₗᵢ[ℂ] Lp ℂ 2
      ((volume : Measure (Torus b.side)).prod (volume : Measure (BathConfiguration b root))) :=
  let e := splitRootConfiguration b root
  Lp.compMeasurePreservingₗᵢ ℂ e.symm ((measurePreserving_splitRootConfiguration b root).symm e)

private def hardSphereIncludedL2 (b : Box) (a : ℝ) : HardSphereL2 b a →L[ℂ] ConfigurationL2 b :=
  (bosonicSubmodule b).subtypeL.comp (hardSphereSubmodule b a).subtypeL

/-- Removing one label after smearing over a given cell. -/
def hardSphereCellAnnihilation (b : Box) (root : Fin b.particles) (a : ℝ)
    (f : Lp ℂ 2 (volume : Measure (Torus b.side))) {Q : Set (Torus b.side)} (hQ : MeasurableSet Q) :
    HardSphereL2 b a →L[ℂ] Lp ℂ 2 (volume : Measure (BathConfiguration b root)) :=
  (Real.sqrt (b.particles : ℝ) : ℂ) • (partialInnerProductL (cellTestWave b f hQ)).comp
    ((splitRootL2 b root).toContinuousLinearMap.comp (hardSphereIncludedL2 b a))

set_option maxHeartbeats 700000 in
theorem hardSphereCellAnnihilation_ae (b : Box) (root : Fin b.particles)
    {a : ℝ} (f : Lp ℂ 2 (volume : Measure (Torus b.side))) {Q : Set (Torus b.side)} (hQ : MeasurableSet Q)
    (ψ : HardSphereL2 b a) :
    hardSphereCellAnnihilation b root a f hQ ψ =ᵐ[volume] fun Y : BathConfiguration b root ↦
      (Real.sqrt (b.particles : ℝ) : ℂ) *
        ∫ x in Q, conj (f x) * ψ.val.val ((splitRootConfiguration b root).symm (x, Y)) := by
  let μ := (volume : Measure (Torus b.side))
  let ν := (volume : Measure (BathConfiguration b root))
  let e := splitRootConfiguration b root
  let fQ := cellTestWave b f hQ
  let g := splitRootL2 b root ψ.val.val
  let H := partialInnerProductL fQ g
  let c : ℂ := Real.sqrt (b.particles : ℝ)
  have hG : g =ᵐ[μ.prod ν] fun p ↦ ψ.val.val (e.symm p) :=
    Lp.coeFn_compMeasurePreserving _ ((measurePreserving_splitRootConfiguration b root).symm e)
  have hSwap : MeasurePreserving Prod.swap (ν.prod μ) (μ.prod ν) := Measure.measurePreserving_swap
  have hFib : ∀ᵐ Y ∂ν, ∀ᵐ x ∂μ, g (x, Y) = ψ.val.val (e.symm (x, Y)) :=
    Measure.ae_ae_of_ae_prod (hSwap.quasiMeasurePreserving.ae hG)
  change (c • H) =ᵐ[ν] _
  filter_upwards [Lp.coeFn_smul c H, partialInnerProductL_ae fQ g, hFib] with Y hScale hH hY
  change (c • H) Y = c * H Y at hScale
  rw [hScale, hH]
  apply congrArg (c * ·)
  unfold partialInnerProductAmplitude
  rw [← integral_indicator hQ]
  apply integral_congr_ae
  filter_upwards [cellTestWave_ae b f hQ, hY] with x hf hg
  change fQ x = Q.indicator f x at hf
  rw [hf, hg]
  by_cases hx : x ∈ Q <;> simp [e, hx]

theorem sq_norm_cellTestWave_eq (b : Box) (f : Lp ℂ 2 (volume : Measure (Torus b.side)))
    {Q : Set (Torus b.side)} (hQ : MeasurableSet Q) :
    ENNReal.ofReal (‖cellTestWave b f hQ‖ ^ 2) = ∫⁻ x in Q, ‖f x‖ₑ ^ 2 := by
  rw [← lintegral_sq_enorm_Lp_eq, ← lintegral_indicator hQ]
  apply lintegral_congr_ae
  filter_upwards [cellTestWave_ae b f hQ] with x hx
  rw [hx]
  by_cases h : x ∈ Q <;> simp [h]

set_option maxHeartbeats 650000 in
/-- The operator norm has no particle-number factor when the cell can
contain at most one hard-sphere center. -/
theorem norm_hardSphereCellAnnihilation_le (b : Box) (root : Fin b.particles)
    {a : ℝ} (f : Lp ℂ 2 (volume : Measure (Torus b.side))) {Q : Set (Torus b.side)} (hQ : MeasurableSet Q)
    (hDiam : ∀ x ∈ Q, ∀ y ∈ Q, torusDistance b.side x y ≤ a) :
    ‖hardSphereCellAnnihilation b root a f hQ‖ ≤ ‖cellTestWave b f hQ‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro ψ
  let A := hardSphereCellAnnihilation b root a f hQ
  let ν := (volume : Measure (BathConfiguration b root))
  let H (Y : BathConfiguration b root) :=
    ∫ x in Q, conj (f x) * ψ.val.val ((splitRootConfiguration b root).symm (x, Y))
  let c : ℂ := Real.sqrt (b.particles : ℝ)
  have hC : ‖c‖ₑ ^ (2 : ℕ) = (b.particles : ℝ≥0∞) := by
    dsimp only [c]
    rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      ← ENNReal.ofReal_pow (Real.sqrt_nonneg _), Real.sq_sqrt (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
  have hMass : ENNReal.ofReal (‖A ψ‖ ^ 2) =
      (b.particles : ℝ≥0∞) * ∫⁻ Y, ‖H Y‖ₑ ^ 2 ∂ν := by
    rw [← lintegral_sq_enorm_Lp_eq]
    calc
      _ = ∫⁻ Y, ‖c * H Y‖ₑ ^ 2 ∂ν := by
        apply lintegral_congr_ae
        filter_upwards [hardSphereCellAnnihilation_ae b root f hQ ψ] with Y hY
        exact congrArg (fun z : ℂ ↦ ‖z‖ₑ ^ (2 : ℕ)) hY
      _ = _ := by
        simp only [enorm_mul, mul_pow, hC]
        exact lintegral_const_mul' _ _ (ENNReal.natCast_ne_top _)
  have hBound := hardSphereL2_cell_annihilation_sq_le b root hQ hDiam f ψ
  change (b.particles : ℝ≥0∞) * (∫⁻ Y, ‖H Y‖ₑ ^ 2 ∂ν) ≤ _ at hBound
  rw [← hMass, ← sq_norm_cellTestWave_eq, lintegral_sq_enorm_Lp_eq,
    ← ENNReal.ofReal_mul (sq_nonneg _), ← mul_pow] at hBound
  change ENNReal.ofReal (‖A ψ‖ ^ 2) ≤ ENNReal.ofReal ((‖cellTestWave b f hQ‖ * ‖ψ‖) ^ 2) at hBound
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp
    ((ENNReal.ofReal_le_ofReal_iff (sq_nonneg _)).mp hBound)

theorem norm_hardSphereCellAnnihilation_apply_le (b : Box) (root : Fin b.particles)
    {a : ℝ} (f : Lp ℂ 2 (volume : Measure (Torus b.side))) {Q : Set (Torus b.side)} (hQ : MeasurableSet Q)
    (hDiam : ∀ x ∈ Q, ∀ y ∈ Q, torusDistance b.side x y ≤ a) (ψ : HardSphereL2 b a) :
    ‖hardSphereCellAnnihilation b root a f hQ ψ‖ ≤ ‖cellTestWave b f hQ‖ * ‖ψ‖ :=
  ((hardSphereCellAnnihilation b root a f hQ).le_opNorm ψ).trans
    (mul_le_mul_of_nonneg_right (norm_hardSphereCellAnnihilation_le b root f hQ hDiam) (norm_nonneg ψ))

end
end BoseEinstein
