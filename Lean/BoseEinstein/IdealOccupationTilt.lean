import BoseEinstein.IdealDispersionReference

/-!
# Entropy control of changes to a one-body dispersion
-/

namespace BoseEinstein

noncomputable section

theorem occupationGapEnergy_nonneg {g : Mode → ℝ} (hg : ∀ k, 0 ≤ g k) (n : Mode →₀ ℕ) :
    0 ≤ occupationGapEnergy g n :=
  Finset.sum_nonneg (fun k _ ↦ mul_nonneg (Nat.cast_nonneg _) (hg k))

theorem occupationGapEnergy_mono {g h : Mode → ℝ} (hgh : ∀ k, g k ≤ h k) (n : Mode →₀ ℕ) :
    occupationGapEnergy g n ≤ occupationGapEnergy h n :=
  Finset.sum_le_sum (fun k _ ↦ mul_le_mul_of_nonneg_left (hgh k) (Nat.cast_nonneg _))

theorem occupationGapEnergy_sub (g h : Mode → ℝ) (n : Mode →₀ ℕ) :
    occupationGapEnergy (fun k ↦ g k - h k) n = occupationGapEnergy g n - occupationGapEnergy h n := by
  simp only [occupationGapEnergy, mul_sub, Finset.sum_sub_distrib]

theorem occupationGapEnergy_const_mul (a : ℝ) (g : Mode → ℝ) (n : Mode →₀ ℕ) :
    occupationGapEnergy (fun k ↦ a * g k) n = a * occupationGapEnergy g n := by
  simp only [occupationGapEnergy, Finset.mul_sum]
  exact Finset.sum_congr rfl (fun k _ ↦ by ring)

theorem summable_exp_neg_of_quadratic_gap_bound (L : SideLength) {a : ℝ} (ha : 0 < a)
    {g : Mode → ℝ} (hG : ∀ k, a * momentumNorm L k ^ 2 ≤ g k) :
    Summable (fun k ↦ Real.exp (-g k)) := by
  let T : Temperature := ⟨a⁻¹, inv_pos.2 ha⟩
  refine (summable_oneParticleBoltzmannWeight L T).of_nonneg_of_le (fun _ ↦ Real.exp_nonneg _) (fun k ↦ ?_)
  unfold oneParticleBoltzmannWeight
  change Real.exp (-g k) ≤ Real.exp (-momentumNorm L k ^ 2 / a⁻¹)
  rw [div_inv_eq_mul, show -momentumNorm L k ^ 2 * a = -(a * momentumNorm L k ^ 2) by ring]
  exact Real.exp_le_exp.2 (neg_le_neg (hG k))

/-- The expected removed gap is bounded by the ideal entropy defect plus
the logarithmic pressure change. The entropy may be that of the actual
spectral weights when it is bounded by the measured entropy. -/
theorem idealDispersion_expectedRemovedGap_le {I : Type*}
    (g δ : Mode → ℝ) (hδ : ∀ k, 0 ≤ δ k)
    (hGap : ∀ k, 0 < g k - δ k) (hSum : Summable (fun k ↦ Real.exp (-(g k - δ k))))
    (n : I → Mode →₀ ℕ) (hn : Function.Injective n) (p : I → ℝ) (hp : ∀ i, 0 ≤ p i)
    (hP : HasSum p 1) (hEnergy : Summable (fun i ↦ p i * occupationGapEnergy g (n i)))
    {S : ℝ} (hS : S ≤ ∑' i, Real.negMulLog (p i)) :
    Summable (fun i ↦ p i * occupationGapEnergy δ (n i)) ∧
      (∑' i, p i * occupationGapEnergy δ (n i)) ≤
        ((∑' i, p i * occupationGapEnergy g (n i)) - S + idealDispersionLogPartition g) +
        (idealDispersionLogPartition (fun k ↦ g k - δ k) - idealDispersionLogPartition g) := by
  let E (i : I) := p i * occupationGapEnergy g (n i)
  let M (i : I) := p i * occupationGapEnergy δ (n i)
  have hM : Summable M := hEnergy.of_nonneg_of_le
    (fun i ↦ mul_nonneg (hp i) (occupationGapEnergy_nonneg hδ (n i)))
    (fun i ↦ mul_le_mul_of_nonneg_left (occupationGapEnergy_mono
      (fun k ↦ by linarith only [hGap k]) (n i)) (hp i))
  have hR : HasSum (fun i ↦ p i * occupationGapEnergy (fun k ↦ g k - δ k) (n i))
      ((∑' i, E i) - (∑' i, M i)) := by
    have h := (show Summable E from hEnergy).hasSum.sub hM.hasSum
    exact h.congr_fun (fun i ↦ by dsimp only [E, M]; rw [occupationGapEnergy_sub, mul_sub])
  have h := (idealDispersion_entropy_le_energy_add_logPartition _ hGap hSum n hn p hp hP hR).2
  change Summable M ∧
    (∑' i, M i) ≤ ((∑' i, E i) - S + idealDispersionLogPartition g) +
      (idealDispersionLogPartition (fun k ↦ g k - δ k) - idealDispersionLogPartition g)
  exact ⟨hM, by linarith only [hS, h]⟩

end
end BoseEinstein
