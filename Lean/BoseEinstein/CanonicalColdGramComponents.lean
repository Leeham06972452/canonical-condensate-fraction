import BoseEinstein.MarkedSegmentRingStringBound
import BoseEinstein.CanonicalMarkedColdHeatMass

/-! # Product-coordinate integrals for Gram strings and rings -/

namespace BoseEinstein.MarkedSegment

open MeasureTheory OAI.HardSphere
open scoped ENNReal

noncomputable section

variable {X : Type*} [MeasurableSpace X]

/-- Positions of all vertices of a string, beginning and ending at its
specified endpoints. -/
def gramStringVertices {n : ℕ} (x : X) (z : Fin n → X) (y : X) : Fin (n + 2) → X :=
  Fin.cons x (Fin.snoc z y)

/-- The kernel weight over the actual consecutive vertices of the string. -/
def gramStringWeight (U : X × X → ℝ≥0∞) (n : ℕ) (x : X) (z : Fin n → X) (y : X) : ℝ≥0∞ :=
  ∏ i : Fin (n + 1), U (gramStringVertices x z y i.castSucc, gramStringVertices x z y i.succ)

omit [MeasurableSpace X] in
private theorem gramStringVertices_zero (x y : X) (z : Fin 0 → X) :
    gramStringVertices x z y = Fin.cons x (Fin.cons y (fun i : Fin 0 ↦ i.elim0)) := by
  funext i
  refine Fin.cases ?_ (fun j ↦ ?_) i
  · simp [gramStringVertices]
  · change Fin.snoc (α := fun _ ↦ X) z y j = _
    rw [Subsingleton.elim j (Fin.last 0), Fin.snoc_last]
    rfl

omit [MeasurableSpace X] in
@[simp] theorem gramStringWeight_zero (U : X × X → ℝ≥0∞) (x y : X) (z : Fin 0 → X) :
    gramStringWeight U 0 x z y = U (x, y) := by
  rw [gramStringWeight, Fin.prod_univ_one, gramStringVertices_zero]
  rfl

omit [MeasurableSpace X] in
private theorem gramStringVertices_succ (n : ℕ) (x y : X) (z : Fin (n + 1) → X) :
    gramStringVertices x z y =
      Fin.cons x (gramStringVertices (z 0) (fun i : Fin n ↦ z i.succ) y) := by
  funext i
  refine Fin.cases ?_ (fun j ↦ ?_) i
  · simp [gramStringVertices]
  · simp only [gramStringVertices, Fin.cons_succ]
    refine Fin.lastCases ?_ (fun l ↦ ?_) j
    · simp
    · rw [Fin.snoc_castSucc]
      refine Fin.cases ?_ (fun t ↦ ?_) l
      · simp
      · rw [show t.succ.castSucc = t.castSucc.succ from rfl, Fin.cons_succ, Fin.snoc_castSucc]

omit [MeasurableSpace X] in
theorem gramStringWeight_succ (U : X × X → ℝ≥0∞) (n : ℕ) (x y : X) (z : Fin (n + 1) → X) :
    gramStringWeight U (n + 1) x z y =
      U (x, z 0) * gramStringWeight U n (z 0) (fun i : Fin n ↦ z i.succ) y := by
  rw [gramStringWeight, Fin.prod_univ_succ, gramStringVertices_succ]
  rfl

theorem measurable_gramStringWeight (U : X × X → ℝ≥0∞) (hU : Measurable U) (n : ℕ) :
    Measurable (fun p : X × (Fin n → X) × X ↦ gramStringWeight U n p.1 p.2.1 p.2.2) := by
  have hCoord (i : Fin (n + 2)) :
      Measurable (fun p : X × (Fin n → X) × X ↦ gramStringVertices p.1 p.2.1 p.2.2 i) := by
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · exact measurable_fst
    · refine Fin.lastCases ?_ (fun l ↦ ?_) j
      · simpa only [gramStringVertices, Fin.cons_succ, Fin.snoc_last] using
          (measurable_snd.snd : Measurable (fun p : X × (Fin n → X) × X ↦ p.2.2))
      · simp only [gramStringVertices, Fin.cons_succ, Fin.snoc_castSucc]
        exact (measurable_pi_apply l).comp measurable_snd.fst
  exact Finset.measurable_fun_prod _ fun i _ ↦ hU.comp ((hCoord i.castSucc).prodMk (hCoord i.succ))

set_option maxHeartbeats 1800000 in
/-- Integrating the original consecutive Gram edges over the interior
vertices gives precisely the positive kernel power at the two endpoints. -/
theorem lintegral_gramStringWeight_eq_kernelPower (μ : Measure X) [SigmaFinite μ]
    (U : X × X → ℝ≥0∞) (hU : Measurable U) (n : ℕ) (x y : X) :
    (∫⁻ z : Fin n → X, gramStringWeight U n x z y ∂Measure.pi (fun _ : Fin n ↦ μ)) =
      kernelPower μ U n (x, y) := by
  induction n generalizing x with
  | zero => simp only [gramStringWeight_zero, lintegral_const, Measure.pi_empty_univ, mul_one, kernelPower]
  | succ n ih =>
    let E := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ X) 0
    let ν := Measure.pi (fun _ : Fin n ↦ μ)
    have hE : MeasurePreserving E.symm (μ.prod ν) (Measure.pi fun _ : Fin (n + 1) ↦ μ) :=
      (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ μ) 0).symm E
    have hES (p : X × (Fin n → X)) : E.symm p = Fin.cons (α := fun _ ↦ X) p.1 p.2 := by
      simp only [E, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv, Equiv.coe_fn_mk,
        Fin.insertNth_zero, cast_eq]
    let G (p : X × (Fin n → X)) := gramStringWeight U n p.1 p.2 y
    have hG : Measurable G := (measurable_gramStringWeight U hU n).comp
      (measurable_fst.prodMk (measurable_snd.prodMk measurable_const))
    have hF (p : X × (Fin n → X)) :
        gramStringWeight U (n + 1) x (E.symm p) y = U (x, p.1) * G p := by
      rw [hES, gramStringWeight_succ]
      simp only [G, Fin.cons_zero, Fin.cons_succ]
    have hUₓ : Measurable (fun a : X ↦ U (x, a)) := hU.comp (measurable_const.prodMk measurable_id)
    calc
      _ = ∫⁻ p, gramStringWeight U (n + 1) x (E.symm p) y ∂μ.prod ν :=
        (hE.lintegral_comp_emb E.symm.measurableEmbedding _).symm
      _ = ∫⁻ a : X, ∫⁻ z : Fin n → X, U (x, a) * G (a, z) ∂ν ∂μ := by
        simp_rw [hF]
        exact lintegral_prod _ ((hUₓ.comp measurable_fst).mul hG).aemeasurable
      _ = _ := by
        apply lintegral_congr
        intro a
        have hGa : Measurable (fun z : Fin n → X ↦ G (a, z)) := hG.comp (measurable_const.prodMk measurable_id)
        rw [lintegral_const_mul _ hGa]
        exact congrArg (U (x, a) * ·) (ih a)

/-- A rooted closed ring is the diagonal of the same integrated string,
integrated over its common endpoint. -/
theorem lintegral_gramRingWeight_eq_kernelPower (μ : Measure X) [SigmaFinite μ]
    (U : X × X → ℝ≥0∞) (hU : Measurable U) (n : ℕ) :
    (∫⁻ p : X × (Fin n → X), gramStringWeight U n p.1 p.2 p.1
      ∂μ.prod (Measure.pi fun _ : Fin n ↦ μ)) =
      ∫⁻ x, kernelPower μ U n (x, x) ∂μ := by
  have hG : Measurable (fun p : X × (Fin n → X) ↦ gramStringWeight U n p.1 p.2 p.1) :=
    (measurable_gramStringWeight U hU n).comp (measurable_fst.prodMk (measurable_snd.prodMk measurable_fst))
  rw [lintegral_prod _ hG.aemeasurable]
  exact lintegral_congr fun x ↦ lintegral_gramStringWeight_eq_kernelPower μ U hU n x x

/-- A closed ring written directly on its cyclic vertex list. -/
def gramRingWeight (U : X × X → ℝ≥0∞) (n : ℕ) (x : Fin (n + 1) → X) : ℝ≥0∞ :=
  ∏ i, U (x i, x (finRotate (n + 1) i))

theorem measurable_gramRingWeight (U : X × X → ℝ≥0∞) (hU : Measurable U) (n : ℕ) :
    Measurable (gramRingWeight U n) :=
  Finset.measurable_fun_prod _ (fun i _ ↦ hU.comp
    ((measurable_pi_apply i).prodMk (measurable_pi_apply (finRotate (n + 1) i))))

omit [MeasurableSpace X] in
theorem gramRingWeight_cons (U : X × X → ℝ≥0∞) (n : ℕ) (x : X) (p : Fin n → X) :
    gramRingWeight U n (Fin.cons x p) = gramStringWeight U n x p x := by
  unfold gramRingWeight gramStringWeight
  refine Finset.prod_congr rfl (fun i _ ↦ ?_)
  have hA (i : Fin (n + 1)) : gramStringVertices x p x i.castSucc = Fin.cons (α := fun _ ↦ X) x p i := by
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · rfl
    · rw [show j.succ.castSucc = j.castSucc.succ from rfl]
      simp only [gramStringVertices, Fin.cons_succ, Fin.snoc_castSucc]
  have hB (i : Fin (n + 1)) : gramStringVertices x p x i.succ =
      Fin.cons (α := fun _ ↦ X) x p (finRotate (n + 1) i) := by
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · rw [finRotate_last, Fin.cons_zero]
      rw [gramStringVertices, Fin.cons_succ, Fin.snoc_last]
    · rw [show finRotate (n + 1) j.castSucc = j.succ from finRotate_of_lt j.isLt]
      simp only [gramStringVertices, Fin.cons_succ, Fin.snoc_castSucc]
  rw [hA, hB]

/-- The flat product measure on the vertices of a cyclic component
gives the same rooted ring diagonal. -/
theorem lintegral_gramRingWeight_flat_eq_kernelPower (μ : Measure X) [SigmaFinite μ]
    (U : X × X → ℝ≥0∞) (hU : Measurable U) (n : ℕ) :
    (∫⁻ z : Fin (n + 1) → X, gramRingWeight U n z ∂Measure.pi (fun _ : Fin (n + 1) ↦ μ)) =
      ∫⁻ x, kernelPower μ U n (x, x) ∂μ := by
  let E := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ X) 0
  let ν := Measure.pi (fun _ : Fin n ↦ μ)
  have hE : MeasurePreserving E.symm (μ.prod ν) (Measure.pi fun _ : Fin (n + 1) ↦ μ) :=
    (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ μ) 0).symm E
  have hES (p : X × (Fin n → X)) : E.symm p = Fin.cons (α := fun _ ↦ X) p.1 p.2 := by
    simp only [E, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv, Equiv.coe_fn_mk,
      Fin.insertNth_zero, cast_eq]
  calc
    _ = ∫⁻ p, gramRingWeight U n (E.symm p) ∂μ.prod ν :=
      (hE.lintegral_comp (measurable_gramRingWeight U hU n)).symm
    _ = ∫⁻ p, gramStringWeight U n p.1 p.2 p.1 ∂μ.prod ν :=
      lintegral_congr fun p ↦ by rw [hES, gramRingWeight_cons]
    _ = _ := lintegral_gramRingWeight_eq_kernelPower μ U hU n

end
end BoseEinstein.MarkedSegment
