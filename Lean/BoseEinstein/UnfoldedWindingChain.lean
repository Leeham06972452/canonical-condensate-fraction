import BoseEinstein.WindingFibre

/-!
# Unfolding successive torus edges

Independent endpoint and winding variables give independent Euclidean
displacements. The lifted increments determine the original endpoint
configuration at every step.
-/

namespace BoseEinstein

open MeasureTheory
open scoped ENNReal

noncomputable section

private def liftSteps {X E Y : Type*} (liftEdge : X → E → Y) (endVertex : E → X) :
    (n : ℕ) → X → (Fin n → E) → Fin n → Y
  | 0, _, _ => Fin.elim0
  | n + 1, x, p => Fin.cons (α := fun _ : Fin (n + 1) ↦ Y) (liftEdge x (p 0))
      (liftSteps liftEdge endVertex n (endVertex (p 0)) (fun i ↦ p i.succ))

private theorem measurable_liftSteps {X E Y : Type*} [MeasurableSpace X] [MeasurableSpace E]
    [MeasurableSpace Y] {liftEdge : X → E → Y} {endVertex : E → X}
    (hLift : Measurable (Function.uncurry liftEdge)) (hEnd : Measurable endVertex) (n : ℕ) :
    Measurable (Function.uncurry (liftSteps liftEdge endVertex n)) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    let P := X × (Fin (n + 1) → E)
    have h₀ : Measurable (fun p : P ↦ p.2 0) := (measurable_pi_apply 0).comp measurable_snd
    have hh : Measurable (fun p : P ↦ liftEdge p.1 (p.2 0)) :=
      hLift.comp (measurable_fst.prodMk h₀)
    have ht : Measurable (fun p : P ↦ liftSteps liftEdge endVertex n (endVertex (p.2 0))
        (fun i : Fin n ↦ p.2 i.succ)) := ih.comp
      ((hEnd.comp h₀).prodMk (measurable_pi_iff.mpr (fun i ↦ (measurable_pi_apply i.succ).comp measurable_snd)))
    apply measurable_pi_iff.mpr
    intro j
    refine Fin.cases ?_ (fun i ↦ ?_) j
    · exact hh
    · exact ((measurable_pi_apply i).comp ht)

private theorem liftSteps_preserving {X E Y : Type*} [MeasurableSpace X] [MeasurableSpace E]
    [MeasurableSpace Y] {liftEdge : X → E → Y} {endVertex : E → X}
    (μ : Measure E) (ν : Measure Y) [SigmaFinite μ] [SigmaFinite ν]
    (hLift : Measurable (Function.uncurry liftEdge)) (hEnd : Measurable endVertex)
    (hPres : ∀ x, MeasurePreserving (liftEdge x) μ ν) (n : ℕ) (x : X) :
    MeasurePreserving (liftSteps liftEdge endVertex n x)
      (Measure.pi (fun _ : Fin n ↦ μ)) (Measure.pi (fun _ : Fin n ↦ ν)) := by
  induction n generalizing x with
  | zero =>
    refine ⟨measurable_const, ?_⟩
    rw [Measure.pi_of_empty, Measure.pi_of_empty,
      Measure.map_dirac' (f := liftSteps liftEdge endVertex 0 x) measurable_const]
    congr 1
  | succ n ih =>
    let A := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ E) 0
    let B := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ Y) 0
    let μ₀ := Measure.pi (fun _ : Fin n ↦ μ)
    let ν₀ := Measure.pi (fun _ : Fin n ↦ ν)
    have hA : MeasurePreserving A (Measure.pi (fun _ : Fin (n + 1) ↦ μ)) (μ.prod μ₀) :=
      measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ μ) 0
    have hB : MeasurePreserving B.symm (ν.prod ν₀) (Measure.pi (fun _ : Fin (n + 1) ↦ ν)) :=
      (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ ν) 0).symm B
    let G (p : E × (Fin n → E)) := (liftEdge x p.1, liftSteps liftEdge endVertex n (endVertex p.1) p.2)
    have hG : MeasurePreserving G (μ.prod μ₀) (ν.prod ν₀) := by
      change MeasurePreserving
        (fun p : E × (Fin n → E) ↦ (liftEdge x p.1, liftSteps liftEdge endVertex n (endVertex p.1) p.2))
        (μ.prod μ₀) (ν.prod ν₀)
      apply (hPres x).skew_product (g := fun e q ↦ liftSteps liftEdge endVertex n (endVertex e) q)
      · exact (measurable_liftSteps hLift hEnd n).comp
          ((hEnd.comp measurable_fst).prodMk measurable_snd)
      · exact Filter.Eventually.of_forall (fun e ↦ (ih (endVertex e)).map_eq)
    have hCons (z : Fin (n + 1) → E) :
        z = Fin.cons (α := fun _ : Fin (n + 1) ↦ E) (A z).1 (A z).2 := by
      have h : A.symm (A z) = z := A.symm_apply_apply z
      simpa only [A, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv, Equiv.coe_fn_mk,
        Fin.insertNth_zero, cast_eq] using h.symm
    have hOut (p : Y × (Fin n → Y)) : B.symm p =
        Fin.cons (α := fun _ : Fin (n + 1) ↦ Y) p.1 p.2 := by
      simp only [B, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv, Equiv.coe_fn_mk,
        Fin.insertNth_zero, cast_eq]
    have hEq : liftSteps liftEdge endVertex (n + 1) x = B.symm ∘ G ∘ A := by
      funext z
      change liftSteps liftEdge endVertex (n + 1) x z = B.symm (G (A z))
      calc
        _ = liftSteps liftEdge endVertex (n + 1) x
            (Fin.cons (α := fun _ : Fin (n + 1) ↦ E) (A z).1 (A z).2) :=
          congrArg (liftSteps liftEdge endVertex (n + 1) x) (hCons z)
        _ = _ := by
          rw [hOut]
          simp only [liftSteps, G, Fin.cons_zero, Fin.cons_succ]
    rw [hEq]
    exact (hB.comp hG).comp hA

/-- The data on an edge after projecting its end to the torus. -/
abbrev WindingEdge (b : Box) := Configuration b × (Direction b → ℤ)

abbrev windingEdgeMeasure (b : Box) : Measure (WindingEdge b) :=
  (volume : Measure (Configuration b)).prod (Measure.count : Measure (Direction b → ℤ))

/-- The successive Euclidean displacements starting at a specified torus vertex. -/
def unfoldWindingChain (b : Box) (n : ℕ) :=
  liftSteps (liftWindingEndpoint b) Prod.fst n

theorem unfoldWindingChain_preserving (b : Box) (n : ℕ) (X : Configuration b) :
    MeasurePreserving (unfoldWindingChain b n X)
      (Measure.pi (fun _ : Fin n ↦ windingEdgeMeasure b))
      (Measure.pi (fun _ : Fin n ↦ (volume : Measure (ConfigurationDisplacement b)))) :=
  liftSteps_preserving (windingEdgeMeasure b) volume (measurable_liftWindingEndpoint_uncurry b)
    measurable_fst (liftWindingEndpoint_preserving b) n X


/-- The last torus vertex of a chain, including the empty chain. -/
def windingChainEnd (b : Box) : (n : ℕ) → Configuration b → (Fin n → WindingEdge b) → Configuration b
  | 0, X, _ => X
  | n + 1, _, q => windingChainEnd b n (q 0).1 (fun i ↦ q i.succ)

private theorem displaceConfiguration_add_steps (b : Box) (X : Configuration b)
    (z w : ConfigurationDisplacement b) :
    displaceConfiguration b (displaceConfiguration b X z) w = displaceConfiguration b X (z + w) := by
  funext i j
  change (X i j + (z (i, j) : AddCircle b.side.val)) + (w (i, j) : AddCircle b.side.val) =
    X i j + ((z (i, j) + w (i, j) : ℝ) : AddCircle b.side.val)
  rw [AddCircle.coe_add, add_assoc]

private theorem displaceConfiguration_zero_step (b : Box) (X : Configuration b) :
    displaceConfiguration b X 0 = X := by
  funext i j
  change X i j + ((0 : ℝ) : AddCircle b.side.val) = X i j
  rw [AddCircle.coe_zero, add_zero]

theorem displaceConfiguration_unfoldWindingChain (b : Box) (n : ℕ) (X : Configuration b)
    (q : Fin n → WindingEdge b) :
    displaceConfiguration b X (∑ i : Fin n, unfoldWindingChain b n X q i) = windingChainEnd b n X q := by
  induction n generalizing X with
  | zero =>
    simp only [Finset.univ_eq_empty, Finset.sum_empty, windingChainEnd, displaceConfiguration_zero_step]
  | succ n ih =>
    rw [Fin.sum_univ_succ]
    simp only [unfoldWindingChain, liftSteps, Fin.cons_zero, Fin.cons_succ, windingChainEnd]
    rw [← displaceConfiguration_add_steps, liftWindingEndpoint,
      show displaceConfiguration b X (windingDisplacement b (X, (q 0).1) (q 0).2) = (q 0).1 from
        displaceConfiguration_windingDisplacement b (X, (q 0).1) (q 0).2]
    exact ih (q 0).1 (fun i ↦ q i.succ)

/-- Each projected chain has a unique closing winding with zero total displacement. -/
theorem existsUnique_zeroWindingClosing (b : Box) (n : ℕ) (X : Configuration b)
    (q : Fin n → WindingEdge b) :
    ∃! a : Direction b → ℤ,
      (∑ i : Fin n, unfoldWindingChain b n X q i) +
        liftWindingEndpoint b (windingChainEnd b n X q) (X, a) = 0 := by
  let z := ∑ i : Fin n, unfoldWindingChain b n X q i
  let Y := windingChainEnd b n X q
  have h : displaceConfiguration b Y (-z) = X := by
    dsimp only [Y]
    rw [← displaceConfiguration_unfoldWindingChain b n X q]
    change displaceConfiguration b (displaceConfiguration b X z) (-z) = X
    rw [displaceConfiguration_add_steps, add_neg_cancel, displaceConfiguration_zero_step]
  obtain ⟨a, ha, hu⟩ := existsUnique_windingDisplacement b (Y, X) (-z) h
  have ha' : z + liftWindingEndpoint b Y (X, a) = 0 := by
    change z + windingDisplacement b (Y, X) a = 0
    rw [ha, add_neg_cancel]
  refine ⟨a, ha', fun r hr ↦ hu r ?_⟩
  exact eq_neg_of_add_eq_zero_right (show z + windingDisplacement b (Y, X) r = 0 from hr)

end
end BoseEinstein
