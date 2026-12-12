import BoseEinstein.IdealDispersionPressure
import BoseEinstein.IdealAnnulusAtomicEntropy
import BoseEinstein.CuttingCollarEntropy

/-!
# Ideal variational comparison for arbitrary positive mode gaps
-/

namespace BoseEinstein

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

noncomputable section

/-- Product geometric law with a prescribed dispersion. -/
def idealDispersionReference (gap : Mode → ℝ) (hgap : ∀ k, 0 < gap k) : Measure (Mode → ℕ) :=
  Measure.infinitePi (fun k ↦ geometricMeasure (idealGeometricSuccess (gap k) (hgap k).le))

instance (gap : Mode → ℝ) (hgap : ∀ k, 0 < gap k) :
    IsProbabilityMeasure (idealDispersionReference gap hgap) := by
  unfold idealDispersionReference
  infer_instance

/-- The sum of the one-body gaps over a finite occupation. -/
def occupationGapEnergy (gap : Mode → ℝ) (n : Mode →₀ ℕ) : ℝ :=
  ∑ k ∈ n.support, (n k : ℝ) * gap k

private theorem tprod_ofReal_eq_ofReal_of_hasProd_dispersion {ι : Type*} {f : ι → ℝ}
    (hf : ∀ i, 0 ≤ f i) {p : ℝ} (hp : HasProd f p) :
    (∏' i, ENNReal.ofReal (f i)) = ENNReal.ofReal p := by
  have h := ENNReal.continuous_ofReal.continuousAt.tendsto.comp hp
  have hprod : HasProd (fun i ↦ ENNReal.ofReal (f i)) (ENNReal.ofReal p) :=
    h.congr' (Filter.Eventually.of_forall (fun s ↦ ENNReal.ofReal_prod_of_nonneg (fun i _ ↦ hf i)))
  exact hprod.tprod_eq

set_option maxHeartbeats 850000 in
/-- The probability of a finite occupation is its Gibbs weight divided
by the product partition function. -/
theorem idealDispersionReference_real_singleton (gap : Mode → ℝ) (hgap : ∀ k, 0 < gap k)
    (hW : Summable (fun k ↦ Real.exp (-gap k))) (n : Mode →₀ ℕ) :
    (idealDispersionReference gap hgap).real {(n : Mode → ℕ)} =
      Real.exp (-(idealDispersionLogPartition gap) - occupationGapEnergy gap n) := by
  let W (k : Mode) := Real.exp (-gap k)
  let f (k : Mode) := W k ^ n k * (1 - W k)
  let E (k : Mode) := (n k : ℝ) * gap k
  have hW₀ (k) : 0 < W k := Real.exp_pos _
  have hW₁ (k) : W k < 1 := Real.exp_lt_one_iff.2 (neg_lt_zero.2 (hgap k))
  have hf (k) : 0 < f k := mul_pos (pow_pos (hW₀ k) _) (sub_pos.2 (hW₁ k))
  have hLog (k) : Real.log (f k) = Real.log (1 - W k) - E k := by
    change Real.log (W k ^ n k * (1 - W k)) = _
    rw [Real.log_mul (pow_ne_zero _ (hW₀ k).ne') (sub_pos.2 (hW₁ k)).ne', Real.log_pow]
    dsimp only [E, W]
    rw [Real.log_exp]
    ring
  have hSup (k) (hk : k ∉ n.support) : E k = 0 := by
    simp only [E, Finsupp.notMem_support_iff.1 hk, Nat.cast_zero, zero_mul]
  have hES : Summable E := summable_of_ne_finset_zero hSup
  have hEt : (∑' k, E k) = occupationGapEnergy gap n := tsum_eq_sum hSup
  have hLS : Summable (fun k ↦ Real.log (1 - W k)) :=
    (summable_idealDispersionLogPartition hW).neg.congr (fun k ↦ by simp [W, idealLogWeight])
  have hT : HasSum (fun k ↦ Real.log (f k)) (-(idealDispersionLogPartition gap) - occupationGapEnergy gap n) := by
    simp only [idealDispersionLogPartition, idealLogWeight, tsum_neg, neg_neg, ← hEt]
    simp_rw [hLog]
    exact hLS.hasSum.sub hES.hasSum
  have h : idealDispersionReference gap hgap {(n : Mode → ℕ)} =
      ENNReal.ofReal (Real.exp (-(idealDispersionLogPartition gap) - occupationGapEnergy gap n)) := by
    calc
      _ = ∏' k, ENNReal.ofReal (f k) := by
        rw [idealDispersionReference, Measure.infinitePi_singleton]
        apply tprod_congr
        intro k
        rw [geometricMeasure_singleton (idealGeometricSuccess_ne_zero (hgap k))]
        simp only [idealGeometricSuccess, sub_sub_cancel, f, W]
      _ = _ := tprod_ofReal_eq_ofReal_of_hasProd_dispersion (fun k ↦ (hf k).le) (Real.hasProd_of_hasSum_log hf hT)
  change (idealDispersionReference gap hgap {(n : Mode → ℕ)}).toReal = _
  rw [h, ENNReal.toReal_ofReal (Real.exp_nonneg _)]

private theorem tsum_injective_atomMass_le_one {I X : Type*} [MeasurableSpace X]
    [MeasurableSingletonClass X] (ν : Measure X) [IsProbabilityMeasure ν]
    (x : I → X) (hx : Function.Injective x) : (∑' i, ν.real {x i}) ≤ 1 := by
  classical
  apply (summable_referenceAtomMass ν hx).tsum_le_of_sum_le
  intro s
  have hDisj : (↑s : Set I).PairwiseDisjoint (fun i ↦ ({x i} : Set X)) := by
    intro i _ j _ hij
    change Disjoint ({x i} : Set X) {x j}
    rw [Set.disjoint_singleton_left, Set.mem_singleton_iff]
    exact fun h ↦ hij (hx h)
  rw [← measureReal_biUnion_finset hDisj (fun i _ ↦ measurableSet_singleton (x i))]
  exact measureReal_le_one

/-- Classical ideal variational bound for the distribution of measured
occupations. It uses only the weighted dispersion energy and positivity
of the reference gaps. -/
theorem idealDispersion_entropy_le_energy_add_logPartition {I : Type*}
    (gap : Mode → ℝ) (hgap : ∀ k, 0 < gap k) (hW : Summable (fun k ↦ Real.exp (-gap k)))
    (n : I → Mode →₀ ℕ) (hn : Function.Injective n)
    (p : I → ℝ) (hp : ∀ i, 0 ≤ p i) (hP : HasSum p 1)
    {A : ℝ} (hA : HasSum (fun i ↦ p i * occupationGapEnergy gap (n i)) A) :
    Summable (fun i ↦ Real.negMulLog (p i)) ∧
      (∑' i, Real.negMulLog (p i)) ≤ A + idealDispersionLogPartition gap := by
  let ν := idealDispersionReference gap hgap
  let x (i : I) : Mode → ℕ := n i
  have hx : Function.Injective x := fun _ _ h ↦ hn (DFunLike.coe_injective h)
  let q (i : I) := ν.real {x i}
  let Z := idealDispersionLogPartition gap
  let U (i : I) := occupationGapEnergy gap (n i)
  have hq (i) : q i = Real.exp (-Z - U i) := idealDispersionReference_real_singleton gap hgap hW (n i)
  have hQ : Summable q := summable_referenceAtomMass ν hx
  have hqBound : (∑' i, q i) ≤ 1 := tsum_injective_atomMass_le_one ν x hx
  let F (i : I) := p i * (Z + U i) + q i - p i
  have hF : HasSum F (Z + A + (∑' i, q i) - 1) := by
    have h := (((hP.mul_right Z).add hA).add hQ.hasSum).sub hP
    rw [one_mul] at h
    exact h.congr_fun (fun i ↦ by dsimp only [F, U]; ring)
  have hPt (i) : Real.negMulLog (p i) ≤ F i := by
    have h := negMulLog_le_reference (hp i) (show 0 < q i by rw [hq]; exact Real.exp_pos _)
    have hLogq : Real.log (q i) = -Z - U i := by rw [hq, Real.log_exp]
    rw [hLogq] at h
    exact h.trans_eq (by dsimp only [F]; ring)
  have hP₀ (i) : 0 ≤ Real.negMulLog (p i) :=
    Real.negMulLog_nonneg (hp i) (le_hasSum hP i (fun j _ ↦ hp j))
  have hS := hF.summable.of_nonneg_of_le hP₀ hPt
  exact ⟨hS, (hasSum_le hPt hS.hasSum hF).trans (by linarith only [hqBound])⟩

end
end BoseEinstein
