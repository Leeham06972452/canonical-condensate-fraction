import BoseEinstein.Gibbs
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Trace comparison from a kinetic energy bound

Convexity bounds each Boltzmann weight by the expectation of the free
Boltzmann weights. Bessel's inequality then bounds the sum over any finite
subset of the interacting eigenvectors.
-/

namespace BoseEinstein

open scoped ENNReal InnerProductSpace

noncomputable section

theorem exp_neg_div_le_weighted_sum {Ω : Type*} (T : Temperature) (E p : Ω → ℝ) {e m : ℝ}
    (hp : ∀ n, 0 ≤ p n) (hP : HasSum p 1) (hE : HasSum (fun n ↦ E n * p n) m) (hm : m ≤ e)
    (hW : Summable (fun n ↦ boltzmannWeight E T n * p n)) :
    Real.exp (-e / T.val) ≤ ∑' n, boltzmannWeight E T n * p n := by
  let w := Real.exp (-e / T.val)
  have hw : 0 ≤ w := (Real.exp_pos _).le
  have hlin := ((hP.mul_left (1 + e / T.val)).sub (hE.div_const T.val)).mul_left w
  have hpoint (n : Ω) : w * ((1 + e / T.val) * p n - E n * p n / T.val) ≤
      boltzmannWeight E T n * p n := calc
    _ = (w * (1 + (e - E n) / T.val)) * p n := by ring
    _ ≤ (w * Real.exp ((e - E n) / T.val)) * p n :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (by rw [add_comm 1]; exact Real.add_one_le_exp _) hw) (hp n)
    _ = _ := by
      dsimp only [w, boltzmannWeight]
      rw [← Real.exp_add]
      congr 2
      ring
  have hg : 1 ≤ (1 + e / T.val) * 1 - m / T.val := by
    have hmT := (div_le_div_iff_of_pos_right T.property).2 hm
    linarith
  exact (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hg hw :
    w ≤ w * ((1 + e / T.val) * 1 - m / T.val)).trans (hasSum_le hpoint hlin hW.hasSum)

theorem boltzmannTraceComparison {ι Ω H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (basis : HilbertBasis Ω ℂ H) (ψ : ι → H) (hψ : Orthonormal ℂ ψ) (T : Temperature)
    (freeEnergy : Ω → ℝ) (energy : ι → ℝ)
    (hf : Summable (boltzmannWeight freeEnergy T))
    (hmean : ∀ i, ∃ m, HasSum (fun n ↦ freeEnergy n * ‖basis.repr (ψ i) n‖ ^ 2) m ∧ m ≤ energy i) :
    Summable (boltzmannWeight energy T) ∧ partitionFunction energy T ≤ partitionFunction freeEnergy T := by
  let p (i : ι) (n : Ω) := ‖basis.repr (ψ i) n‖ ^ 2
  have hp (i : ι) (n : Ω) : 0 ≤ p i n := sq_nonneg _
  have hP (i : ι) : HasSum (p i) 1 := by
    have h := lp.hasSum_norm (by norm_num : 0 < (2 : ℝ≥0∞).toReal) (basis.repr (ψ i))
    simpa [p, Real.rpow_two, hψ.norm_eq_one i] using h
  have hW (i : ι) : Summable (fun n ↦ boltzmannWeight freeEnergy T n * p i n) := by
    refine Summable.of_nonneg_of_le (fun n ↦ mul_nonneg (boltzmannWeight_pos freeEnergy T n).le (hp i n))
      (fun n ↦ ?_) hf
    have hp1 : p i n ≤ 1 := le_hasSum (hP i) n (fun j _ ↦ hp i j)
    exact mul_le_of_le_one_right (boltzmannWeight_pos freeEnergy T n).le hp1
  have hpoint (i : ι) : boltzmannWeight energy T i ≤ ∑' n, boltzmannWeight freeEnergy T n * p i n := by
    obtain ⟨m, hm, hi⟩ := hmean i
    exact exp_neg_div_le_weighted_sum T freeEnergy (p i) (hp i) (hP i) hm hi (hW i)
  have hfin (s : Finset ι) : ∑ i ∈ s, boltzmannWeight energy T i ≤ partitionFunction freeEnergy T := by
    have hs : HasSum (fun n ↦ ∑ i ∈ s, boltzmannWeight freeEnergy T n * p i n)
        (∑ i ∈ s, ∑' n, boltzmannWeight freeEnergy T n * p i n) :=
      hasSum_sum fun i _ ↦ (hW i).hasSum
    refine (Finset.sum_le_sum (fun i _ ↦ hpoint i)).trans (hasSum_le (fun n ↦ ?_) hs hf.hasSum)
    rw [← Finset.mul_sum]
    apply mul_le_of_le_one_right (boltzmannWeight_pos freeEnergy T n).le
    calc
      ∑ i ∈ s, p i n = ∑ i ∈ s, ‖⟪ψ i, basis n⟫_ℂ‖ ^ 2 := by
        apply Finset.sum_congr rfl
        intro i _
        rw [show p i n = ‖basis.repr (ψ i) n‖ ^ 2 from rfl, basis.repr_apply_apply, norm_inner_symm]
      _ ≤ ‖basis n‖ ^ 2 := hψ.sum_inner_products_le _
      _ = 1 := by rw [basis.orthonormal.norm_eq_one n, one_pow]
  have he : Summable (boltzmannWeight energy T) :=
    summable_of_sum_le (fun i ↦ (boltzmannWeight_pos energy T i).le) hfin
  exact ⟨he, he.tsum_le_of_sum_le hfin⟩

end
end BoseEinstein
