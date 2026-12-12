import BoseEinstein.EntropyTail

/-!
# The annular comparison for low momenta

Occupations below the cutoff and occupations in a separated momentum
annulus involve disjoint sets of modes. The upper-tail bound in Section 12
follows once the reference law assigns exponentially small mass to an
annular deficit.
-/

namespace BoseEinstein

open MeasureTheory InformationTheory
open scoped ENNReal

noncomputable section

namespace Occupation

variable {N : ℕ}

/-- Number of particles in the closed annulus with the given radii. -/
def annulusCount (n : Occupation N) (L : SideLength) (r R : ℝ) : ℕ :=
  n.counts.sum (fun k m ↦ if r ≤ momentumNorm L k ∧ momentumNorm L k ≤ R then m else 0)

def annulusFraction (n : Occupation N) (L : SideLength) (r R : ℝ) : ℝ :=
  (n.annulusCount L r R : ℝ) / N

theorem ballCount_add_annulusCount_le (n : Occupation N) (L : SideLength)
    {κ r R : ℝ} (hsep : κ < r) :
    n.ballCount L κ + n.annulusCount L r R ≤ N := by
  classical
  refine le_trans ?_ n.total.le
  unfold Occupation.ballCount annulusCount Finsupp.sum
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro k _
  by_cases hk : momentumNorm L k ≤ κ
  · have hnot : ¬ r ≤ momentumNorm L k := not_le_of_gt (hk.trans_lt hsep)
    simp [hk, hnot]
  · simp only [ite_eq_right hk, zero_add]
    split_ifs <;> simp

theorem fraction_add_annulusFraction_le_one (n : Occupation N) (L : SideLength)
    {κ r R : ℝ} (hsep : κ < r) :
    n.fraction L κ + n.annulusFraction L r R ≤ 1 := by
  have h := n.ballCount_add_annulusCount_le L (R := R) hsep
  by_cases hN : N = 0
  · simp [fraction, annulusFraction, hN]
  · have hn : 0 < (N : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)
    rw [fraction, annulusFraction, ← add_div, div_le_one hn]
    exact_mod_cast h

end Occupation

/-- On the good annulus event, the low-momentum excess is bounded
deterministically. On its complement the excess is at most one. -/
theorem meanUpperTail_le_add_annulusEvent (law : OccupationLaw) (ρ : ℝ)
    (b : Box) (T : Temperature) {κ r R m δ : ℝ} (hsep : κ < r) (hδ : 0 ≤ δ)
    (hm : 1 - m ≤ idealFraction ρ T + δ) :
    meanUpperTail law ρ b T κ ≤ δ +
      (law b T : Measure (Occupation b.particles)).real
        {n | n.annulusFraction b.side r R < m} := by
  let μ : Measure (Occupation b.particles) := law b T
  let A : Set (Occupation b.particles) := {n | n.annulusFraction b.side r R < m}
  let tail (n : Occupation b.particles) := max (n.fraction b.side κ - idealFraction ρ T) 0
  let bad := A.indicator (fun _ : Occupation b.particles ↦ (1 : ℝ))
  have hA : MeasurableSet A := .of_discrete
  have ht₀ (n : Occupation b.particles) : 0 ≤ tail n := le_max_right _ _
  have ht₁ (n : Occupation b.particles) : tail n ≤ 1 := by
    apply max_le _ zero_le_one
    linarith [n.fraction_le_one b.side κ, idealFraction_nonneg ρ T]
  have ht : Integrable tail μ := (integrable_const (1 : ℝ)).mono'
    Measurable.of_discrete.aestronglyMeasurable (ae_of_all _ fun n ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (ht₀ n)]
      exact ht₁ n)
  have hb : Integrable bad μ := (integrable_const (1 : ℝ)).indicator hA
  have hpoint (n : Occupation b.particles) : tail n ≤ δ + bad n := by
    by_cases h : n ∈ A
    · have hb₁ : bad n = 1 := Set.indicator_of_mem h _
      rw [hb₁]
      linarith [ht₁ n]
    · have hb₀ : bad n = 0 := Set.indicator_of_notMem h _
      rw [hb₀, add_zero]
      apply max_le _ hδ
      have hcount := n.fraction_add_annulusFraction_le_one b.side (R := R) hsep
      have h' : m ≤ n.annulusFraction b.side r R := le_of_not_gt h
      linarith
  have h := integral_mono ht ((integrable_const δ).add hb) hpoint
  have hbad : (∫ n, bad n ∂μ) = μ.real A := by
    dsimp only [bad]
    rw [integral_indicator hA, setIntegral_const, smul_eq_mul, mul_one]
  change (∫ n, tail n ∂μ) ≤ ∫ n, δ + bad n ∂μ at h
  rw [integral_add (integrable_const _) hb, integral_const, probReal_univ, one_smul, hbad] at h
  exact h

theorem meanUpperTail_le_of_entropy_and_annulus (law : OccupationLaw) (ρ : ℝ)
    (b : Box) (T : Temperature) (ν : ProbabilityMeasure (Occupation b.particles))
    {κ r R m δ t : ℝ} (hsep : κ < r) (hδ : 0 ≤ δ) (ht : 0 < t)
    (hm : 1 - m ≤ idealFraction ρ T + δ)
    (hν : (ν : Measure (Occupation b.particles)).real {n | n.annulusFraction b.side r R < m} ≤
      Real.exp (-t))
    (hKL : klDiv (law b T : Measure (Occupation b.particles)) (ν : Measure (Occupation b.particles)) ≠ ⊤) :
    meanUpperTail law ρ b T κ ≤
      δ + ((klDiv (law b T : Measure (Occupation b.particles)) (ν : Measure (Occupation b.particles))).toReal +
        Real.log 2) / t := by
  apply (meanUpperTail_le_add_annulusEvent law ρ b T hsep hδ hm).trans
  exact add_le_add_right (measureReal_le_of_exp_small_reference _ _ .of_discrete ht hν hKL) δ

end
end BoseEinstein
