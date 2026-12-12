import BoseEinstein.WarmTransportAcceptedDrawKernel
import BoseEinstein.DeletionTransportEndpointConditionedDraw
import BoseEinstein.DeletionTransportRetainedRemainderLaw

/-! The measured accepted readout is the finite mixture obtained by
fixing the deleted endpoint label before the accepted route draw. -/

namespace BoseEinstein

open GoodSiteRouting MeasureTheory ProbabilityTheory Set
open scoped Classical ENNReal

noncomputable section

variable {E D Y : Type*} [MeasurableSpace E] [MeasurableSpace D] [MeasurableSpace Y]
  [Countable D] [MeasurableSingletonClass D]

private theorem restrict_eq_sum_range_atoms {A : Type*} [Fintype A]
    (μ : Measure D) (emit : A ↪ D) :
    μ.restrict (Set.range emit) = ∑ a, μ {emit a} • Measure.dirac (emit a) := by
  apply Measure.ext_of_singleton
  intro d
  rw [Measure.restrict_apply (measurableSet_singleton d), Measure.finsetSum_apply]
  simp_rw [Measure.smul_apply, smul_eq_mul, Measure.dirac_apply' _ (measurableSet_singleton d)]
  by_cases hd : d ∈ Set.range emit
  · obtain ⟨a, rfl⟩ := hd
    rw [Finset.sum_eq_single a]
    · simp [singleton_inter_of_mem (Set.mem_range_self a)]
    · intro b _ hba
      simp [emit.injective.eq_iff, hba]
    · simp
  · have hInter : {d} ∩ Set.range emit = ∅ := by
      ext b
      by_cases hb : b = d <;> simp [hb, hd]
    rw [hInter, measure_empty]
    symm
    apply Finset.sum_eq_zero
    intro a _
    simp [show emit a ≠ d from fun h ↦ hd ⟨a, h⟩]

/-- Expand a measured accepted readout as the sum over its original
accepted atoms, retaining all of their original probabilities. -/
theorem warmTransportAcceptedReadout_eq_sum_atoms
    {Atom : Type*} [Fintype Atom] (R : Kernel E D) [IsMarkovKernel R] {A : Set (E × D)}
    (hA : MeasurableSet A) (L : Kernel (E × D) Y) [IsMarkovKernel L] (e : E) (emit : Atom ↪ D)
    (hRange : (R e).restrict (Prod.mk e ⁻¹' A) = (R e).restrict (Set.range emit))
    (hMass : R e (Prod.mk e ⁻¹' A) = 1) :
    warmTransportAcceptedReadout R A L e = ∑ atom, R e {emit atom} • L (e, emit atom) := by
  ext S hS
  rw [warmTransportAcceptedReadout_apply R A hA L e hS, warmTransportAcceptedDrawKernel_apply R A hA,
    hMass, ite_eq_right one_ne_zero, inv_one, one_smul, hRange, restrict_eq_sum_range_atoms,
    lintegral_finsetSum_measure, Measure.finsetSum_apply]
  apply Finset.sum_congr rfl
  intro atom _
  rw [lintegral_smul_measure, Measure.smul_apply, lintegral_dirac]

variable {I : Type*} [Fintype I] [MeasurableSpace I] [MeasurableSingletonClass I]

set_option maxHeartbeats 1400000 in
/-- For any readout that agrees on positive physical route atoms, the
measured accepted kernel equals the endpoint-by-endpoint mixture of
those readouts under the conditioned site PMFs. -/
theorem warmTransportAcceptedReadout_signed_eq_conditionedEndpoint
    {base depth level : ℕ} {Good : (j : ℕ) → Child (base ^ j) → Prop}
    {O : (j : ℕ) → Child (base ^ j) → Option (Obstacle base)} {x y : ℕ → Child base}
    (hb : 4 ≤ base) (hAccept : Accepted depth Good O x y)
    (hChild : ∀ j < depth, ∀ (v : Child (base ^ j)) (u : Child base), Good j v → Safe (O j v) u →
      Good (j + 1) (nextPoint base j (v, u)))
    (R : Kernel E D) [IsMarkovKernel R] {A : Set (E × D)} (hA : MeasurableSet A)
    (L : Kernel (E × D) Y) [IsMarkovKernel L] (e : E)
    (emit : (GoodRoutePath Good x y level × (Child (base ^ level) → I)) ↪ D)
    (hRange : (R e).restrict (Prod.mk e ⁻¹' A) = (R e).restrict (Set.range emit))
    (hMass : R e (Prod.mk e ⁻¹' A) = 1)
    (draw : Child (base ^ level) → PMF I) (hinge : Child (base ^ level))
    (T : GoodRoutePath Good x y level → (Child (base ^ level) → I) → SignedMeasure Y) :
    let mass := acceptedRouteMass hb hAccept hChild level
    let w p a := mass p * deletionLabelAssignmentMass (fun j ↦ (draw j).toMeasure) a
    let w₀ i p a := mass p *
      deletionLabelAssignmentMass (fun j ↦ (deletionConditionedSitePMF draw hinge i j).toMeasure) a
    let C := warmTransportAcceptedReadout R A L
    let _ : IsMarkovKernel C := isMarkovKernel_warmTransportAcceptedReadout R A hA L
    (∀ p a, R e {emit (p, a)} = ENNReal.ofReal (w p a)) →
    (∀ p a, 0 < w p a → (L (e, emit (p, a))).toSignedMeasure = T p a) →
    (C e).toSignedMeasure =
      ∑ i, (draw hinge).toMeasure.real {i} • (∑ p, ∑ a, w₀ i p a • T p a) := by
  intro mass w w₀ C hC hAtom hRead
  let P := GoodRoutePath Good x y level
  let Atom := P × (Child (base ^ level) → I)
  have hW (d : Atom) : 0 ≤ w d.1 d.2 :=
    mul_nonneg (acceptedRouteMass_nonneg hb hAccept hChild level d.1) (deletionLabelAssignmentMass_nonneg _ _)
  have hSum : (C e).toSignedMeasure = ∑ d : Atom, w d.1 d.2 • (L (e, emit d)).toSignedMeasure := by
    ext S hS
    have he := congrArg (fun μ : Measure Y ↦ (μ S).toReal)
      (warmTransportAcceptedReadout_eq_sum_atoms R hA L e emit hRange hMass)
    change (C e S).toReal = _ at he
    rw [Measure.finsetSum_apply] at he
    simp_rw [Measure.smul_apply, smul_eq_mul, hAtom] at he
    rw [ENNReal.toReal_sum (fun d _ ↦
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top (L (e, emit d)) S)).ne)] at he
    simp_rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (hW _)] at he
    let ev : SignedMeasure Y →+ ℝ :=
      { toFun := fun W ↦ W S, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
    change (C e).toSignedMeasure S = ev (∑ d : Atom, w d.1 d.2 • (L (e, emit d)).toSignedMeasure)
    rw [map_sum, Measure.toSignedMeasure_apply_measurable hS, measureReal_def]
    simp_rw [show ∀ d : Atom, ev (w d.1 d.2 • (L (e, emit d)).toSignedMeasure) =
      w d.1 d.2 * ((L (e, emit d)) S).toReal from fun d ↦ by
        change (w d.1 d.2 • (L (e, emit d)).toSignedMeasure) S = _
        rw [smul_apply, smul_eq_mul, Measure.toSignedMeasure_apply_measurable hS, measureReal_def]]
    exact he
  have hTransport : (∑ d : Atom, w d.1 d.2 • (L (e, emit d)).toSignedMeasure) =
      ∑ p, ∑ a, w p a • T p a := by
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro p _
    apply Finset.sum_congr rfl
    intro a _
    by_cases h : 0 < w p a
    · simp only [hRead p a h]
    · rw [show w p a = 0 from le_antisymm (le_of_not_gt h) (hW (p, a)), zero_smul, zero_smul]
  rw [hSum, hTransport]
  exact deletionAcceptedRouteDraw_conditionedEndpoint hb hAccept hChild hinge (draw hinge)
    (fun _ ↦ draw) (fun _ ↦ rfl) T

private theorem deletionReadout_averagedLikelihood_signed_eq_sum
    {X Z B : Type*} [MeasurableSpace X] [MeasurableSpace Z] [Fintype B]
    (π : Measure X) (φ : X → Z) (hφ : Measurable φ) (K : Kernel Z Y) [IsMarkovKernel K]
    (w : B → ℝ) (hw : ∀ b, 0 ≤ w b) (F : B → X → ℝ)
    (hMeas : ∀ b, Measurable (F b)) (hNonneg : ∀ b x, 0 ≤ F b x) (hInt : ∀ b, Integrable (F b) π) :
    let P (a : B) := π.withDensity fun x ↦ ENNReal.ofReal (F a x)
    let _ (a : B) : IsFiniteMeasure (P a) := isFiniteMeasure_withDensity_ofReal (hInt a).2
    let Q := π.withDensity (fun x ↦ ENNReal.ofReal (averagedDeletionLikelihood Finset.univ w F x))
    let _ : IsFiniteMeasure Q := isFiniteMeasure_withDensity_ofReal
      (integrable_finsetSum _ fun a _ ↦ (hInt a).const_mul (w a)).2
    (K ∘ₘ Q.map φ).toSignedMeasure = ∑ a, w a • (K ∘ₘ (P a).map φ).toSignedMeasure := by
  intro P hP Q hQ
  have hMap : Q.map φ = ∑ b, ENNReal.ofReal (w b) • (P b).map φ :=
    averagedDeletionLikelihood_map_eq_sum π Finset.univ w F (fun a _ ↦ hw a) (fun a _ ↦ hNonneg a)
      (fun a _ ↦ hMeas a) φ hφ
  ext S hS
  rw [Measure.toSignedMeasure_apply_measurable hS, measureReal_def, Measure.bind_apply hS K.aemeasurable,
    hMap, lintegral_finsetSum_measure]
  have hB (a : B) : (∫⁻ x, K x S ∂(ENNReal.ofReal (w a) • (P a).map φ)) =
      ENNReal.ofReal (w a) * (K ∘ₘ (P a).map φ) S := by
    rw [lintegral_smul_measure, smul_eq_mul, Measure.bind_apply hS K.aemeasurable]
  simp_rw [hB]
  rw [ENNReal.toReal_sum (fun a _ ↦
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top (K ∘ₘ (P a).map φ) S)).ne)]
  simp_rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (hw _)]
  let ev : SignedMeasure Y →+ ℝ :=
    { toFun := fun W ↦ W S, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
  change _ = ev (∑ b, w b • (K ∘ₘ (P b).map φ).toSignedMeasure)
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro b _
  change _ = (w b • (K ∘ₘ (P b).map φ).toSignedMeasure) S
  simp only [smul_apply, smul_eq_mul, Measure.toSignedMeasure_apply_measurable hS, measureReal_def]

set_option maxHeartbeats 1800000 in
/-- Fold the conditioned finite endpoint mixture into the positive
averaged Gibbs likelihood for each fixed hinge. The label-specific
readout erases its hinge before the random naming. -/
theorem deletionConditionedReadout_signed_eq_likelihoodMixture
    {X : Type*} [MeasurableSpace X] {Z : I → Type*} [∀ i, MeasurableSpace (Z i)]
    (π : Measure X) (φ : ∀ i, X → Z i) (hφ : ∀ i, Measurable (φ i))
    (K : ∀ i, Kernel (Z i) Y) [∀ i, IsMarkovKernel (K i)]
    {J P : Type*} [Fintype J] [DecidableEq J] [Fintype P]
    (hinge : J) (draw : J → PMF I) (mass : P → ℝ) (hMass : ∀ p, 0 ≤ mass p)
    (F : I → P → (J → I) → X → ℝ)
    (hMeas : ∀ i p l, Measurable (F i p l))
    (hNonneg : ∀ i p l x, 0 ≤ F i p l x)
    (hInt : ∀ i p l, Integrable (F i p l) π) :
    let single (i : I) (p : P) (l : J → I) := π.withDensity (fun x ↦ ENNReal.ofReal (F i p l x))
    let _ (i : I) (p : P) (l : J → I) : IsFiniteMeasure (single i p l) :=
      isFiniteMeasure_withDensity_ofReal (hInt i p l).2
    let fixed (i : I) := deletionConditionedSitePMF draw hinge i
    let w (i : I) (d : P × (J → I)) :=
      mass d.1 * deletionLabelAssignmentMass (fun j ↦ (fixed i j).toMeasure) d.2
    let R (i : I) := averagedDeletionLikelihood Finset.univ (w i) (fun d ↦ F i d.1 d.2)
    let Q (i : I) := π.withDensity (fun x ↦ ENNReal.ofReal (R i x))
    let _ (i : I) : IsFiniteMeasure (Q i) := isFiniteMeasure_withDensity_ofReal
      (integrable_finsetSum _ fun d _ ↦ (hInt i d.1 d.2).const_mul (w i d)).2
    let T (p : P) (l : J → I) :=
      (K (l hinge) ∘ₘ (single (l hinge) p l).map (φ (l hinge))).toSignedMeasure
    (∑ i, (draw hinge).toMeasure.real {i} • (∑ p, ∑ l, w i (p, l) • T p l)) =
      ∑ i, (draw hinge).toMeasure.real {i} • (K i ∘ₘ (Q i).map (φ i)).toSignedMeasure := by
  intro single hSingle fixed w R Q hQ T
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  have hw (d : P × (J → I)) : 0 ≤ w i d :=
    mul_nonneg (hMass d.1) (deletionLabelAssignmentMass_nonneg _ _)
  rw [deletionReadout_averagedLikelihood_signed_eq_sum π (φ i) (hφ i) (K i)
    (w i) hw (fun d ↦ F i d.1 d.2) (fun d ↦ hMeas i d.1 d.2)
    (fun d ↦ hNonneg i d.1 d.2) (fun d ↦ hInt i d.1 d.2), Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro p _
  apply Finset.sum_congr rfl
  intro l _
  by_cases h : 0 < w i (p, l)
  · have hMassL : 0 < deletionLabelAssignmentMass (fun j ↦ (fixed i j).toMeasure) l :=
      pos_of_mul_pos_right h (hMass p)
    have hLabel := deletionLabelAssignmentMass_pos_support (fixed i) l hMassL hinge
    have hEq : l hinge = i := by simpa [fixed, deletionConditionedSitePMF, PMF.support_pure] using hLabel
    exact congrArg (fun j ↦ w i (p, l) • (K j ∘ₘ (single j p l).map (φ j)).toSignedMeasure) hEq
  · rw [show w i (p, l) = 0 from le_antisymm (le_of_not_gt h) (hw (p, l)), zero_smul, zero_smul]

set_option maxHeartbeats 1700000 in
/-- The actual measured accepted route readout is the finite mixture
of named fixed-hinge Gibbs likelihoods. -/
theorem warmTransportAcceptedReadout_signed_eq_fixedHingeLikelihood
    {X : Type*} [MeasurableSpace X] {Z : I → Type*} [∀ i, MeasurableSpace (Z i)]
    {base depth level : ℕ} {Good : (j : ℕ) → Child (base ^ j) → Prop}
    {O : (j : ℕ) → Child (base ^ j) → Option (Obstacle base)} {x y : ℕ → Child base}
    (hb : 4 ≤ base) (hAccept : Accepted depth Good O x y)
    (hChild : ∀ j < depth, ∀ (v : Child (base ^ j)) (u : Child base), Good j v → Safe (O j v) u →
      Good (j + 1) (nextPoint base j (v, u)))
    (R : Kernel E D) [IsMarkovKernel R] {A : Set (E × D)} (hA : MeasurableSet A)
    (L : Kernel (E × D) Y) [IsMarkovKernel L] (e : E)
    (emit : (GoodRoutePath Good x y level × (Child (base ^ level) → I)) ↪ D)
    (hRange : (R e).restrict (Prod.mk e ⁻¹' A) = (R e).restrict (Set.range emit))
    (hMass : R e (Prod.mk e ⁻¹' A) = 1)
    (draw : Child (base ^ level) → PMF I) (hinge : Child (base ^ level))
    (π : Measure X) (φ : ∀ i, X → Z i) (hφ : ∀ i, Measurable (φ i))
    (K : ∀ i, Kernel (Z i) Y) [∀ i, IsMarkovKernel (K i)]
    (F : I → GoodRoutePath Good x y level → (Child (base ^ level) → I) → X → ℝ)
    (hMeas : ∀ i p l, Measurable (F i p l))
    (hNonneg : ∀ i p l x, 0 ≤ F i p l x)
    (hInt : ∀ i p l, Integrable (F i p l) π) :
    let mass := acceptedRouteMass hb hAccept hChild level
    let w p l := mass p * deletionLabelAssignmentMass (fun j ↦ (draw j).toMeasure) l
    let w₀ i p l := mass p *
      deletionLabelAssignmentMass (fun j ↦ (deletionConditionedSitePMF draw hinge i j).toMeasure) l
    let single (i : I) p l := π.withDensity (fun x ↦ ENNReal.ofReal (F i p l x))
    let Atom := GoodRoutePath Good x y level × (Child (base ^ level) → I)
    let RR (i : I) := averagedDeletionLikelihood Finset.univ (fun d : Atom ↦ w₀ i d.1 d.2) (fun d ↦ F i d.1 d.2)
    let Q (i : I) := π.withDensity (fun x ↦ ENNReal.ofReal (RR i x))
    let _ (i : I) : IsFiniteMeasure (Q i) := isFiniteMeasure_withDensity_ofReal
      (integrable_finsetSum (Finset.univ : Finset Atom) fun d _ ↦ (hInt i d.1 d.2).const_mul (w₀ i d.1 d.2)).2
    let C := warmTransportAcceptedReadout R A L
    let _ : IsMarkovKernel C := isMarkovKernel_warmTransportAcceptedReadout R A hA L
    (∀ p l, R e {emit (p, l)} = ENNReal.ofReal (w p l)) →
    (∀ p l, 0 < w p l →
      L (e, emit (p, l)) = (K (l hinge)) ∘ₘ (single (l hinge) p l).map (φ (l hinge))) →
    (C e).toSignedMeasure =
      ∑ i, (draw hinge).toMeasure.real {i} • (K i ∘ₘ (Q i).map (φ i)).toSignedMeasure := by
  intro mass w w₀ single Atom RR Q hQ C hC hAtoms hAtomsRead
  let _ (i : I) p l : IsFiniteMeasure (single i p l) := isFiniteMeasure_withDensity_ofReal (hInt i p l).2
  let T p l := (K (l hinge) ∘ₘ (single (l hinge) p l).map (φ (l hinge))).toSignedMeasure
  have hAtomsSigned p l (h : 0 < w p l) : (L (e, emit (p, l))).toSignedMeasure = T p l := by
    ext S hS
    dsimp only [T]
    rw [Measure.toSignedMeasure_apply_measurable hS, Measure.toSignedMeasure_apply_measurable hS, hAtomsRead p l h]
  exact (warmTransportAcceptedReadout_signed_eq_conditionedEndpoint hb hAccept hChild R hA L e emit hRange
    hMass draw hinge T hAtoms hAtomsSigned).trans
      (deletionConditionedReadout_signed_eq_likelihoodMixture π φ hφ K hinge draw mass
        (acceptedRouteMass_nonneg hb hAccept hChild level) F hMeas hNonneg hInt)

end
end BoseEinstein
