import BoseEinstein.SparseProbeBoundedQuarterGain

/-! A finite normalized budget for retained quarter-probe roots. -/

namespace BoseEinstein

open MeasureTheory Set
open GoodSiteRouting OAI.HardSphere OAI.HardSphere.Wiener OpenArmFreezeContext
open scoped Classical ENNReal

noncomputable section

local notation "Frozen" root => (Finset.univ.erase root)

variable (b : Box) {m : ℕ}

/-- Exterior weights for a marked root and target in each labelled branch. -/
abbrev QuarterRetainedExteriorWeight :=
  (τ σ : Equiv.Perm (Fin b.particles)) → (root : Fin b.particles) →
    Child m → SubperiodFrozenMarkExterior b (Frozen root) → ℝ≥0∞

/-- Old-root tests on the physical live and frozen record. -/
abbrev QuarterRetainedOldTest :=
  (τ σ : Equiv.Perm (Fin b.particles)) → (root : Fin b.particles) →
    Child m → SubperiodFrozenMarkSample b (Frozen root) → ℝ≥0∞

/-- Normalized mean of the marked exterior weights under the exact tilted
subperiod branch law, including both permutation multiplicities. -/
def quarterRetainedRootMean (v : Interaction) (T : Temperature) (l : ℝ) {t : ℝ} (ht : 0 < t)
    (S : Finset (Child m)) (w : Torus b.side → ℝ)
    (old : QuarterRetainedOldTest b (m := m)) (F : QuarterRetainedExteriorWeight b (m := m)) : ℝ≥0∞ :=
  let Z := canonicalStaticFieldLoopMeasure b v T w (-1) univ
  let c := ENNReal.ofReal ((b.particles.factorial : ℝ)⁻¹)
  (Z⁻¹ * c ^ 2) * (∑ τ, ∑ σ, ∑ root, ∑ i ∈ S, ∫⁻ p,
    let E := splitTiltedSubperiodArms b (Frozen root) p
    F τ σ root i E.1.1 * old τ σ root i E ∂staticProbeSubperiodLiftedBranch b v l ht τ σ w)

variable {b}

set_option maxHeartbeats 1450000 in
/-- The retained root mass at the field-adjusted target volume pays for
both the usable proposal gain and the average bath rejection. -/
theorem quarterRetainedRootMean_gain_add_contact_ge
    (v : Interaction) (T : Temperature) (l : ℝ) {t : ℝ} (ht : 0 < t)
    (S : Finset (Child m)) (w : Torus b.side → ℝ)
    (old : QuarterRetainedOldTest b (m := m))
    (hOld : ∀ τ σ root i, i ∈ S → Measurable (old τ σ root i))
    (loss : (τ σ : Equiv.Perm (Fin b.particles)) → (root : Fin b.particles) →
      Child m → SubperiodFrozenMarkExterior b (Frozen root) → ℝ)
    (hLoss : ∀ τ σ root i, i ∈ S → Measurable (loss τ σ root i))
    (hLoss₀ : ∀ τ σ root i e, 0 ≤ loss τ σ root i e)
    (κ a : ℝ) :
    let W := quarterRetainedRootMean b v T l ht S w old
    let G : QuarterRetainedExteriorWeight b (m := m) :=
      fun τ σ root i e ↦ ENNReal.ofReal κ * ENNReal.ofReal (max 0 (a - loss τ σ root i e))
    ENNReal.ofReal κ * ENNReal.ofReal a * W (fun _ _ _ _ _ ↦ 1) ≤
      W G + ENNReal.ofReal κ * W (fun τ σ root i e ↦ ENNReal.ofReal (loss τ σ root i e)) := by
  intro W G
  let h := ENNReal.ofReal κ
  let k := ENNReal.ofReal a
  let Z := canonicalStaticFieldLoopMeasure b v T w (-1) univ
  let c := ENNReal.ofReal ((b.particles.factorial : ℝ)⁻¹)
  let N := Z⁻¹ * c ^ 2
  let L (τ σ : Equiv.Perm (Fin b.particles)) (root : Fin b.particles) (i : Child m) :=
    let E := splitTiltedSubperiodArms b (Frozen root)
    let μ := staticProbeSubperiodLiftedBranch b v l ht τ σ w
    ∫⁻ p, old τ σ root i (E p) ∂μ
  let C (τ σ : Equiv.Perm (Fin b.particles)) (root : Fin b.particles) (i : Child m) :=
    let E := splitTiltedSubperiodArms b (Frozen root)
    let μ := staticProbeSubperiodLiftedBranch b v l ht τ σ w
    ∫⁻ p, ENNReal.ofReal (loss τ σ root i (E p).1.1) * old τ σ root i (E p) ∂μ
  let P (τ σ : Equiv.Perm (Fin b.particles)) (root : Fin b.particles) (i : Child m) :=
    let E := splitTiltedSubperiodArms b (Frozen root)
    let μ := staticProbeSubperiodLiftedBranch b v l ht τ σ w
    ∫⁻ p, G τ σ root i (E p).1.1 * old τ σ root i (E p) ∂μ
  have hPoint (τ σ : Equiv.Perm (Fin b.particles)) (root : Fin b.particles) (i : Child m) (hi : i ∈ S) :
      h * k * L τ σ root i ≤ P τ σ root i + h * C τ σ root i := by
    let E := splitTiltedSubperiodArms b (Frozen root)
    let O (p : CanonicalSubperiodArmArray b) := old τ σ root i (E p)
    let B (p : CanonicalSubperiodArmArray b) := loss τ σ root i (E p).1.1
    let f (p : CanonicalSubperiodArmArray b) := G τ σ root i (E p).1.1 * O p
    have hO : Measurable O := (hOld τ σ root i hi).comp E.measurable
    have hB : Measurable B := (hLoss τ σ root i hi).comp (measurable_fst.fst.comp E.measurable)
    have hf : Measurable f := ((measurable_const.max (measurable_const.sub hB)).ennreal_ofReal.const_mul h).mul hO
    change h * k * (∫⁻ p, O p ∂_) ≤ (∫⁻ p, f p ∂_) + h * ∫⁻ p, ENNReal.ofReal (B p) * O p ∂_
    rw [← lintegral_const_mul' _ _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top),
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← lintegral_add_left hf]
    apply lintegral_mono
    intro p
    have h₁ : k ≤ ENNReal.ofReal (max 0 (a - B p)) + ENNReal.ofReal (B p) := by
      rw [← ENNReal.ofReal_add (le_max_left _ _) (hLoss₀ τ σ root i (E p).1.1)]
      exact ENNReal.ofReal_le_ofReal (by linarith only [le_max_right (0 : ℝ) (a - B p)])
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h₁ zero_le) zero_le).trans_eq (by
      change h * _ * O p = (h * _) * O p + h * (_ * O p)
      simp only [mul_add, add_mul, mul_assoc, B])
  have hSum := Finset.sum_le_sum fun τ (_ : τ ∈ Finset.univ) ↦
    Finset.sum_le_sum fun σ (_ : σ ∈ Finset.univ) ↦
      Finset.sum_le_sum fun root (_ : root ∈ Finset.univ) ↦
        Finset.sum_le_sum fun i hi ↦ hPoint τ σ root i hi
  simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hSum
  have hFin : W (fun _ _ _ _ _ ↦ 1) = N * ∑ τ, ∑ σ, ∑ root, ∑ i ∈ S, L τ σ root i := by
    simp only [W, quarterRetainedRootMean, one_mul, N, Z, c, L]
  rw [hFin]
  change h * k * (N * _) ≤ N * _ + h * (N * _)
  calc
    _ = N * (h * k * ∑ τ, ∑ σ, ∑ root, ∑ i ∈ S, L τ σ root i) := by ac_rfl
    _ ≤ N * ((∑ τ, ∑ σ, ∑ root, ∑ i ∈ S, P τ σ root i) +
        h * ∑ τ, ∑ σ, ∑ root, ∑ i ∈ S, C τ σ root i) := mul_le_mul_of_nonneg_left hSum zero_le
    _ = _ := by
      change N * ((∑ τ, ∑ σ, ∑ root, ∑ i ∈ S, P τ σ root i) +
        h * ∑ τ, ∑ σ, ∑ root, ∑ i ∈ S, C τ σ root i) =
        N * (∑ τ, ∑ σ, ∑ root, ∑ i ∈ S, P τ σ root i) +
          h * (N * ∑ τ, ∑ σ, ∑ root, ∑ i ∈ S, C τ σ root i)
      rw [mul_add, mul_left_comm N h]

end
end BoseEinstein
