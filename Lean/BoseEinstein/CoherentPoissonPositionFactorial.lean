import BoseEinstein.CoherentPoissonPosition
import Mathlib.Data.Fintype.CardEmbedding

/-!
# Factorial moment measures of coherent positions

Integrating over the coordinates that were not selected gives a power of
the total intensity. The descending factorial counts the ordered selections
and cancels the coherent sector coefficient when the sectors are summed.
-/

namespace BoseEinstein

open MeasureTheory Set
open scoped ENNReal

noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Sum a test function over all choices of ordered distinct particle labels. -/
def coherentPositionFactorialObservable (k : ℕ) (F : (Fin k → Ω) → ℝ≥0∞)
    (z : CoherentPositionConfiguration Ω) : ℝ≥0∞ :=
  ∑ e : Fin k ↪ Fin z.1, F (z.2 ∘ e)

theorem lintegral_coherentPositionSelection (ν : Measure Ω) [IsFiniteMeasure ν]
    {n k : ℕ} (e : Fin k ↪ Fin n) {F : (Fin k → Ω) → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ x : Fin n → Ω, F (x ∘ e) ∂Measure.pi (fun _ ↦ ν)) =
      (∫⁻ x, F x ∂Measure.pi (fun _ ↦ ν)) * ν univ ^ (n - k) := by
  classical
  let p : Fin n → Prop := fun i ↦ i ∈ range e
  let R := {i // p i}
  let C := {i // ¬p i}
  let : Fintype R := Subtype.fintype p
  let : Fintype C := Subtype.fintype (fun i ↦ ¬p i)
  let split := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin n ↦ Ω) p
  let eR : Fin k ≃ R := Equiv.ofInjective e e.injective
  let select := MeasurableEquiv.piCongrLeft (fun _ : Fin k ↦ Ω) eR.symm
  let G : (R → Ω) × (C → Ω) → ℝ≥0∞ := fun z ↦ F (select z.1)
  have hSplit := (measurePreserving_piEquivPiSubtypeProd (fun _ : Fin n ↦ ν) p)
  have hSelect := (measurePreserving_piCongrLeft (fun _ : Fin k ↦ ν) eR.symm)
  have hCardR : Fintype.card R = k := (Fintype.card_congr eR).symm.trans (Fintype.card_fin k)
  have hCardC : Fintype.card C = n - k := by
    rw [Fintype.card_subtype_compl, hCardR, Fintype.card_fin]
  have hComp (x : Fin n → Ω) : G (split x) = F (x ∘ e) := by
    change F (select (split x).1) = F (x ∘ e)
    congr 1
    funext i
    simp [select, split, eR, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply]
    rfl
  simp_rw [← hComp]
  rw [← hSplit.lintegral_map_equiv G split]
  have hG : Measurable G := hF.comp (select.measurable.comp measurable_fst)
  rw [lintegral_prod G hG.aemeasurable]
  dsimp only [G]
  simp_rw [lintegral_const]
  have hMassC : Measure.pi (fun _ : C ↦ ν) univ = ν univ ^ (n - k) := by
    rw [Measure.pi_univ, Finset.prod_const, Finset.card_univ, hCardC]
  rw [hMassC]
  exact (lintegral_mul_const _ (hF.comp select.measurable)).trans
    (congrArg (fun a ↦ a * ν univ ^ (n - k)) (hSelect.lintegral_map_equiv F select).symm)

/-- The factorial moment in a fixed sector is the product intensity on the
selected coordinates, times the sector coefficient and the mass of the unselected bath. -/
theorem coherentPoissonPosition_factorial_sector (ν : Measure Ω) [IsFiniteMeasure ν]
    (n k : ℕ) {F : (Fin k → Ω) → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ x : Fin n → Ω, coherentPositionFactorialObservable k F ⟨n, x⟩
      ∂(coherentConfigurationWeight ν n • Measure.pi (fun _ ↦ ν))) =
      coherentConfigurationWeight ν n * (↑(n.descFactorial k) : ℝ≥0∞) *
        ν univ ^ (n - k) * (∫⁻ x, F x ∂Measure.pi (fun _ ↦ ν)) := by
  classical
  have hMeas (e : Fin k ↪ Fin n) : Measurable (fun x : Fin n → Ω ↦ F (x ∘ e)) :=
    hF.comp (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply (e i))
  rw [lintegral_smul_measure, smul_eq_mul]
  change coherentConfigurationWeight ν n *
    (∫⁻ x : Fin n → Ω, ∑ e : Fin k ↪ Fin n, F (x ∘ e) ∂Measure.pi (fun _ ↦ ν)) = _
  rw [lintegral_finsetSum _ (fun e _ ↦ hMeas e)]
  simp_rw [lintegral_coherentPositionSelection ν _ hF]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_embedding_eq, Fintype.card_fin,
    Fintype.card_fin, nsmul_eq_mul]
  ac_rfl

theorem coherentConfigurationWeight_descFactorial (ν : Measure Ω) {n k : ℕ} (h : k ≤ n) :
    coherentConfigurationWeight ν n * (↑(n.descFactorial k) : ℝ≥0∞) =
      coherentConfigurationWeight ν (n - k) := by
  rw [coherentConfigurationWeight, coherentConfigurationWeight, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  have hfac : (↑((n - k).factorial) : ℝ) * ↑(n.descFactorial k) = ↑n.factorial := by
    exact_mod_cast Nat.factorial_mul_descFactorial h
  have hn : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
  have hnk : (0 : ℝ) < (n - k).factorial := by exact_mod_cast Nat.factorial_pos (n - k)
  field_simp
  linear_combination hfac

theorem measurable_coherentPositionFactorialObservable (k : ℕ)
    {F : (Fin k → Ω) → ℝ≥0∞} (hF : Measurable F) :
    Measurable (coherentPositionFactorialObservable k F) := by
  classical
  refine measurable_coherentPosition_of_sectors fun n ↦ ?_
  change Measurable (fun x : Fin n → Ω ↦ ∑ e : Fin k ↪ Fin n, F (x ∘ e))
  exact Finset.measurable_fun_sum (Finset.univ : Finset (Fin k ↪ Fin n)) fun e _ ↦
    hF.comp (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply (e i))

/-- Every ordered factorial moment measure is the corresponding product of the intensity. -/
theorem coherentPoissonPosition_factorial (ν : Measure Ω) [IsFiniteMeasure ν]
    (k : ℕ) {F : (Fin k → Ω) → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ z, coherentPositionFactorialObservable k F z ∂coherentPoissonPosition ν) =
      ∫⁻ x, F x ∂Measure.pi (fun _ ↦ ν) := by
  let a (n : ℕ) := coherentConfigurationWeight ν n * (↑(n.descFactorial k) : ℝ≥0∞) *
    ν univ ^ (n - k)
  have hPrefix : ∑ i ∈ Finset.range k, a i = 0 := by
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    simp [a, Nat.descFactorial_of_lt (Finset.mem_range.mp hi)]
  have hTail : (∑' i, a (i + k)) = ∑' i, a i := by
    have h := ENNReal.sum_add_tsum_compl (Finset.range k) a
    rw [hPrefix, zero_add] at h
    exact ((notMemRangeEquiv k).symm.tsum_eq (fun j ↦ a j.val)).trans h
  have hCancel (i : ℕ) : a (i + k) = coherentConfigurationWeight ν i * ν univ ^ i := by
    have hk : k ≤ i + k := Nat.le_add_left k i
    unfold a
    rw [coherentConfigurationWeight_descFactorial ν hk, Nat.add_sub_cancel_right]
  have hSum : (∑' i, a i) = 1 := by
    rw [hTail.symm.trans (tsum_congr hCancel)]
    rw [coherentConfigurationWeight_tsum_pow ν (measure_ne_top ν univ)]
    simp [Measure.real]
  have hS (n : ℕ) := coherentPoissonPosition_factorial_sector ν n k hF
  simp only [lintegral_smul_measure, smul_eq_mul] at hS
  rw [lintegral_coherentPoissonPosition ν (measurable_coherentPositionFactorialObservable k hF)]
  simp_rw [hS]
  change (∑' n, a n * (∫⁻ x, F x ∂Measure.pi (fun _ ↦ ν))) = _
  rw [ENNReal.tsum_mul_right, hSum, one_mul]

end
end BoseEinstein
