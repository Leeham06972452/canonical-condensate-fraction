import BoseEinstein.SparseProbeBoundedColdQuarterContactSmall
import BoseEinstein.SparseFieldHardSphereQuarterBathCap

/-! Absorb the physical contact charge into the finite coarse-source density budget. -/

namespace BoseEinstein

open MeasureTheory Set GoodSiteRouting OAI.HardSphere OAI.HardSphere.Wiener OpenArmFreezeContext
open scoped ENNReal Classical

noncomputable section

theorem sparseProbeColdQuarter_absorb_size {I Q : Type*} [Fintype I] [Fintype Q]
    {n : ℕ} (sites : I × Q ↪ Child n) (M : ℕ) {δ H R χ : ℝ} (hδ : 0 ≤ δ) (hH : 0 ≤ H)
    (hR : 0 ≤ R) (hχ : 0 < χ) (hRatio : H ≤ χ * R) (vol : ℝ≥0∞) :
    let S := Finset.univ.map sites
    let η := δ / (8 * (5 * χ) ^ 3 * (M + 1))
    (Fintype.card Q : ℝ≥0∞) * ((2 * ENNReal.ofReal ((5 * H) ^ 3)) * ((Fintype.card I : ℝ≥0∞) * (M : ℝ≥0∞)) *
      ENNReal.ofReal η) * vol ≤ ENNReal.ofReal (δ / 4 * ((S.card : ℝ) * R ^ 3)) * vol := by
  intro S η
  have hEta : 0 ≤ η := by dsimp only [η]; positivity
  have hEtaEq : (8 * (5 * χ) ^ 3 * (M + 1 : ℝ)) * η = δ := by
    have hD : (8 * (5 * χ) ^ 3 * (M + 1 : ℝ)) ≠ 0 := by positivity
    dsimp only [η]
    field_simp
  have hHP : (5 * H) ^ 3 ≤ (5 * χ) ^ 3 * R ^ 3 := by
    refine (pow_le_pow_left₀ (by positivity : 0 ≤ 5 * H) (mul_le_mul_of_nonneg_left hRatio (by norm_num)) 3).trans_eq ?_
    ring
  have hMul : 2 * (5 * H) ^ 3 * (M : ℝ) * η ≤ δ / 4 * R ^ 3 := by
    calc
      _ ≤ 2 * ((5 * χ) ^ 3 * R ^ 3) * (M : ℝ) * η := by gcongr
      _ ≤ 2 * ((5 * χ) ^ 3 * R ^ 3) * (M + 1 : ℝ) * η := by gcongr; linarith
      _ = _ := by
        calc
          _ = (8 * (5 * χ) ^ 3 * (M + 1 : ℝ) * η) / 4 * R ^ 3 := by ring
          _ = _ := by rw [hEtaEq]
  have hCount : S.card = Fintype.card I * Fintype.card Q := by simp [S, Fintype.card_prod]
  refine mul_le_mul' ?_ le_rfl
  have h₁ : ENNReal.ofReal (2 * (5 * H) ^ 3 * (M : ℝ) * η) ≤ ENNReal.ofReal (δ / 4 * R ^ 3) :=
    ENNReal.ofReal_le_ofReal hMul
  have h₂ := mul_le_mul' (a := ((Fintype.card I * Fintype.card Q : ℕ) : ℝ≥0∞)) le_rfl h₁
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)] at h₂
  have hLeft : ENNReal.ofReal ((↑(Fintype.card I * Fintype.card Q) : ℝ) * (2 * (5 * H) ^ 3 * (M : ℝ) * η)) =
      (Fintype.card Q : ℝ≥0∞) * ((2 * ENNReal.ofReal ((5 * H) ^ 3)) * ((Fintype.card I : ℝ≥0∞) * (M : ℝ≥0∞)) *
        ENNReal.ofReal η) := by
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast, Nat.cast_mul,
      ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * (5 * H) ^ 3 * (M : ℝ)), ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * (5 * H) ^ 3),
      ENNReal.ofReal_mul (by norm_num : 0 ≤ (2 : ℝ)), ENNReal.ofReal_ofNat, ENNReal.ofReal_natCast]
    ac_rfl
  rw [hLeft] at h₂
  refine h₂.trans_eq ?_
  rw [← ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [hCount]
  ring

set_option maxHeartbeats 1800000 in
/-- The active sector normalization for the exact quarter field is one
in the centered-contact theorem. -/
theorem sparseProbeColdQuarter_sectorWeight_eq_one_of_active (b : Box) (a : BoundedRepulsion)
    (T : Temperature) {n : ℕ} (S : Finset (Child n)) (ε μ : ℝ) (j : Fin (b.particles + 1)) :
    let radius := torusMeshWidth b.side n
    let f := (coldProbeHalfRegion b.side S (torusMeshCenter b.side) (radius / 4)).indicator (fun _ ↦ (1 : ℝ))
    staticFieldMaxSectorRatio b (.bounded a) T f (-(ε / radius ^ 2)) μ =
      staticFieldSectorRatio b (.bounded a) T f (-(ε / radius ^ 2)) μ j →
    ENNReal.ofReal (staticFieldSectorWeight b (.bounded a) T (sparseProbeQuarterField b.side S ε) (-1) μ j) = 1 := by
  intro radius f hActive
  rw [staticFieldSectorWeight_quarterField_eq]
  have hf : Measurable f := measurable_const.indicator (measurableSet_coldProbeHalfRegion _ _ _ _)
  have hf₁ (x : Torus b.side) : |f x| ≤ 1 := by
    by_cases hx : x ∈ coldProbeHalfRegion b.side S (torusMeshCenter b.side) (radius / 4)
    · simp only [f, indicator_of_mem hx, abs_one, le_rfl]
    · simp only [f, indicator_of_notMem hx, abs_zero, zero_le_one]
  rw [staticFieldSectorWeight_eq_one_of_active b (.bounded a) T hf hf₁ (-(ε / radius ^ 2)) μ j
    (boundedPartitionFunction_pos b a T) hActive, ENNReal.ofReal_one]

/-- Remove the sector weight and absorb the physical balanced contact
estimate at the budget scale `δ / 4`. -/
theorem quarterRetainedRootMean_boundedCold_activeBathLoss_le_budget
    {I Q : Type*} [Fintype I] [Fintype Q] (full : Box) (a : BoundedRepulsion) (T : Temperature)
    {n : ℕ} (sites : I × Q ↪ Child n) {ε μ l t δ H R χ : ℝ} (ht : 0 < t)
    (M : ℕ) (hδ : 0 ≤ δ) (hH : 0 ≤ H) (hR : 0 ≤ R) (hχ : 0 < χ) (hRatio : H ≤ χ * R)
    (j : Fin (full.particles + 1)) :
    let S := Finset.univ.map sites
    let radius := torusMeshWidth full.side n
    let f := (coldProbeHalfRegion full.side S (torusMeshCenter full.side) (radius / 4)).indicator (fun _ ↦ (1 : ℝ))
    let b := full.withParticles j
    let w := sparseProbeQuarterField full.side S ε
    let q := ENNReal.ofReal (staticFieldSectorWeight full (.bounded a) T w (-1) μ j)
    let η := δ / (8 * (5 * χ) ^ 3 * (M + 1))
    let vol := (radius / 4) ^ 3
    staticFieldMaxSectorRatio full (.bounded a) T f (-(ε / radius ^ 2)) μ =
      staticFieldSectorRatio full (.bounded a) T f (-(ε / radius ^ 2)) μ j →
    ∀ old : QuarterRetainedOldTest b (m := n),
    let loss := quarterRetainedRootMean b (.bounded a) T l ht S w old
      (fun τ σ root i e ↦ ENNReal.ofReal (boundedQuarterCenteredBathLoss b a t τ σ root i e))
    q * loss ≤ (Fintype.card Q : ℝ≥0∞) * ((2 * ENNReal.ofReal ((5 * H) ^ 3)) * ((Fintype.card I : ℝ≥0∞) * (M : ℝ≥0∞)) *
      ENNReal.ofReal η) * ENNReal.ofReal vol →
    loss ≤ ENNReal.ofReal (δ / 4 * ((S.card : ℝ) * R ^ 3) * vol) := by
  intro S radius f b w q η vol hActive old loss hLoss
  have hq : q = 1 := sparseProbeColdQuarter_sectorWeight_eq_one_of_active full a T S ε μ j hActive
  rw [hq, one_mul] at hLoss
  refine hLoss.trans ((sparseProbeColdQuarter_absorb_size sites M hδ hH hR hχ hRatio (ENNReal.ofReal vol)).trans_eq ?_)
  rw [← ENNReal.ofReal_mul (by positivity)]

end
end BoseEinstein
