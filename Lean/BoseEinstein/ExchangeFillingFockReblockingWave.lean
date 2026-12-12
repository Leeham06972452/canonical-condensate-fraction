import BoseEinstein.HilbertSumEffects
import Mathlib.Analysis.Normed.Lp.lpHolder
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.LpSpace.Basic

/-!
# Species and particle-number reblocking after exchange

Assignments of species to labelled particles form permutation orbits indexed
by the occupation numbers. A normalized bosonic wave in an occupation sector
has the square root of the orbit size as its change-of-coordinates factor.
-/

namespace BoseEinstein

open Function MeasureTheory
open scoped BigOperators ENNReal

noncomputable section

variable {I S : Type*} [Fintype I] [Fintype S] [DecidableEq S]

/-- Number of labels of each species. -/
def exchangeSpeciesCount (a : I → S) (s : S) : ℕ :=
  Fintype.card {i // a i = s}

theorem sum_exchangeSpeciesCount (a : I → S) :
    (∑ s, exchangeSpeciesCount a s) = Fintype.card I := by
  rw [← Fintype.card_congr (Equiv.sigmaFiberEquiv a), Fintype.card_sigma]
  rfl

/-- The occupation labels at the prescribed total number of particles. -/
abbrev ExchangeOccupations (S : Type*) [Fintype S] (n : ℕ) :=
  {k : S → ℕ // (∑ s, k s) = n}

def exchangeOccupation (a : I → S) : ExchangeOccupations S (Fintype.card I) :=
  ⟨exchangeSpeciesCount a, sum_exchangeSpeciesCount a⟩

/-- Convert a species-preserving collection of bijections of label sets to
one permutation of the total set of particle labels. -/
def exchangePermOfFibres {a b : I → S}
    (e : ∀ s, {i // b i = s} ≃ {i // a i = s}) : Equiv.Perm I :=
  ((Equiv.sigmaFiberEquiv b).symm.trans (Equiv.sigmaCongrRight e)).trans
    (Equiv.sigmaFiberEquiv a)

omit [Fintype I] [Fintype S] [DecidableEq S] in
theorem exchangePermOfFibres_species {a b : I → S}
    (e : ∀ s, {i // b i = s} ≃ {i // a i = s}) (i : I) :
    a (exchangePermOfFibres e i) = b i :=
  (e (b i) ⟨i, rfl⟩).property

omit [Fintype S] in
theorem exchangeSpeciesCount_comp_perm (a : I → S) (p : Equiv.Perm I) :
    exchangeSpeciesCount (a ∘ p) = exchangeSpeciesCount a := by
  funext s
  apply Fintype.card_congr
  exact p.subtypeEquiv (fun _ ↦ Iff.rfl)

/-- Two assignments give the same occupations exactly when a relabelling
takes one assignment to the other. -/
theorem exchangeOccupation_eq_iff {a b : I → S} :
    exchangeOccupation a = exchangeOccupation b ↔ ∃ p : Equiv.Perm I, a ∘ p = b := by
  constructor
  · intro h
    let e (s : S) : {i // b i = s} ≃ {i // a i = s} := Fintype.equivOfCardEq
      (congrFun (congrArg Subtype.val h.symm) s)
    exact ⟨exchangePermOfFibres e, funext (exchangePermOfFibres_species e)⟩
  · rintro ⟨p, rfl⟩
    exact Subtype.ext (exchangeSpeciesCount_comp_perm a p).symm

theorem exchangeOccupation_surjective :
    Surjective (exchangeOccupation (I := I) (S := S)) := by
  intro k
  let e : I ≃ Σ s : S, Fin (k.val s) := Fintype.equivOfCardEq (by
    rw [Fintype.card_sigma]
    simpa using k.property.symm)
  let a : I → S := fun i ↦ (e i).1
  refine ⟨a, Subtype.ext (funext fun s ↦ ?_)⟩
  let f : (Σ s : S, Fin (k.val s)) → S := Sigma.fst
  have h : {z : (Σ s : S, Fin (k.val s)) // f z = s} ≃ Fin (k.val s) :=
    { toFun := fun z ↦ z.property ▸ z.val.2
      invFun := fun j ↦ ⟨⟨s, j⟩, rfl⟩
      left_inv := by rintro ⟨⟨t, j⟩, (h : t = s)⟩; subst t; rfl
      right_inv := fun _ ↦ rfl }
  exact (Fintype.card_congr ((e.subtypeEquiv (fun _ ↦ Iff.rfl)).trans h)).trans (Fintype.card_fin _)

instance exchangeOccupationsFinite (n : ℕ) : Finite (ExchangeOccupations S n) := by
  simpa only [Fintype.card_fin] using
    (Finite.of_surjective _ (exchangeOccupation_surjective (I := Fin n) (S := S)))

/-- The assignments contributing to one normalized multispecies sector. -/
abbrev ExchangeOccupationFiber (k : ExchangeOccupations S (Fintype.card I)) :=
  {a : I → S // exchangeOccupation a = k}

local instance exchangeOccupationFiberFintype (k : ExchangeOccupations S (Fintype.card I)) :
    Fintype (ExchangeOccupationFiber k) := Fintype.ofFinite _

local instance exchangeOccupationsFintype (n : ℕ) : Fintype (ExchangeOccupations S n) :=
  Fintype.ofFinite _

private def exchangePermToFibres (a b : I → S) (p : Equiv.Perm I) (hp : a ∘ p = b) :
    ∀ s, {i // b i = s} ≃ {i // a i = s} :=
  fun _ ↦ p.subtypeEquiv (fun i ↦ by rw [← hp]; rfl)

omit [Fintype I] [Fintype S] [DecidableEq S] in
private theorem exchangePermToFibres_heq (a b : I → S) (p : Equiv.Perm I) (hp : a ∘ p = b) :
    HEq (exchangePermToFibres a (a ∘ p) p rfl) (exchangePermToFibres a b p hp) := by
  subst b
  rfl

private def exchangePermEquivOccupationFiber (a : I → S) :
    Equiv.Perm I ≃ Σ b : ExchangeOccupationFiber (exchangeOccupation a),
      (∀ s, {i // b.val i = s} ≃ {i // a i = s}) where
  toFun p := ⟨⟨a ∘ p, Subtype.ext (exchangeSpeciesCount_comp_perm a p)⟩,
    exchangePermToFibres a (a ∘ p) p rfl⟩
  invFun b := exchangePermOfFibres b.2
  left_inv := by
    intro p
    ext i
    rfl
  right_inv := by
    rintro ⟨⟨b, hb⟩, e⟩
    have he : a ∘ exchangePermOfFibres e = b := funext (exchangePermOfFibres_species e)
    apply Sigma.ext (Subtype.ext he)
    refine (exchangePermToFibres_heq a b _ he).trans (heq_of_eq ?_)
    funext s
    apply Equiv.ext
    rintro ⟨i, hi⟩
    apply Subtype.ext
    change (e (b i) ⟨i, rfl⟩).val = (e s ⟨i, hi⟩).val
    subst s
    rfl

theorem exchangeOccupationFiber_card (k : ExchangeOccupations S (Fintype.card I)) :
    Fintype.card (ExchangeOccupationFiber k) = Nat.multinomial Finset.univ k.val := by
  classical
  obtain ⟨a, rfl⟩ := exchangeOccupation_surjective k
  have hCard := Fintype.card_congr (exchangePermEquivOccupationFiber a)
  rw [Fintype.card_perm, Fintype.card_sigma] at hCard
  have hF (b : ExchangeOccupationFiber (exchangeOccupation a)) :
      Fintype.card (∀ s, {i // b.val i = s} ≃ {i // a i = s}) =
        ∏ s, (exchangeSpeciesCount a s).factorial := by
    rw [Fintype.card_pi]
    refine Finset.prod_congr rfl (fun s _ ↦ ?_)
    have h := congrFun (congrArg Subtype.val b.property) s
    exact (Fintype.card_equiv (Fintype.equivOfCardEq h)).trans (congrArg Nat.factorial h)
  simp only [hF, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hCard
  have hM := Nat.multinomial_spec Finset.univ (exchangeSpeciesCount a)
  rw [sum_exchangeSpeciesCount, hCard] at hM
  apply Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero (by positivity :
    (∏ s, (exchangeSpeciesCount a s).factorial) ≠ 0))
  exact (mul_comm _ _).trans hM.symm

section Positions

variable {X : S → Type*} [∀ s, MeasurableSpace (X s)]
  (μ : ∀ s, Measure (X s)) [∀ s, SigmaFinite (μ s)]

/-- Position space for an assignment, allowing a different torus for each species. -/
abbrev ExchangeAssignmentPositions (X : S → Type*) (a : I → S) := ∀ i, X (a i)

/-- The spatial wave for one specified assignment of species. -/
abbrev ExchangeAssignmentL2 (a : I → S) :=
  Lp ℂ 2 (Measure.pi fun i ↦ μ (a i))

/-- Positions are already grouped into separate lists of length `k s`. -/
abbrev ExchangeSectorPositions (X : S → Type*) (k : S → ℕ) := ∀ s, Fin (k s) → X s

def exchangeSectorMeasure (k : S → ℕ) : Measure (ExchangeSectorPositions X k) :=
  Measure.pi fun s ↦ Measure.pi fun _ : Fin (k s) ↦ μ s

/-- Grouped position space before imposing bosonic symmetry. -/
abbrev ExchangeSectorL2 (k : S → ℕ) := Lp ℂ 2 (exchangeSectorMeasure μ k)

private def exchangeSpeciesFibreFin (a : I → S) (k : ExchangeOccupations S (Fintype.card I))
    (ha : exchangeOccupation a = k) (s : S) : {i // a i = s} ≃ Fin (k.val s) :=
  Fintype.equivOfCardEq (by
    rw [Fintype.card_fin]
    exact congrFun (congrArg Subtype.val ha) s)

private def exchangeFibresFin (a : I → S) (k : ExchangeOccupations S (Fintype.card I))
    (ha : exchangeOccupation a = k) : (Σ s, Fin (k.val s)) ≃ I :=
  (Equiv.sigmaCongrRight fun s ↦ (exchangeSpeciesFibreFin a k ha s).symm).trans
    (Equiv.sigmaFiberEquiv a)

private theorem exchangeFibresFin_species (a : I → S) (k : ExchangeOccupations S (Fintype.card I))
    (ha : exchangeOccupation a = k) (z : Σ s, Fin (k.val s)) :
    a (exchangeFibresFin a k ha z) = z.1 :=
  ((exchangeSpeciesFibreFin a k ha z.1).symm z.2).property

/-- Relabel positions from the regrouped sector back to a chosen assignment. -/
def exchangeJoinSector (a : I → S) (k : ExchangeOccupations S (Fintype.card I))
    (ha : exchangeOccupation a = k) (x : ExchangeSectorPositions X k.val) :
    ExchangeAssignmentPositions X a :=
  MeasurableEquiv.piCongrLeft (fun i ↦ X (a i)) (exchangeFibresFin a k ha)
    (fun z ↦ (exchangeFibresFin_species a k ha z).symm ▸ x z.1 z.2)

private theorem measurePreserving_exchangeFlatten (a : I → S)
    (k : ExchangeOccupations S (Fintype.card I)) (ha : exchangeOccupation a = k) :
    MeasurePreserving
      (fun (x : ExchangeSectorPositions X k.val) (z : Σ s, Fin (k.val s)) ↦
        (exchangeFibresFin_species a k ha z).symm ▸ x z.1 z.2)
      (exchangeSectorMeasure μ k.val)
      (Measure.pi fun z : Σ s, Fin (k.val s) ↦ μ (a (exchangeFibresFin a k ha z))) := by
  classical
  let e := exchangeFibresFin a k ha
  let F (x : ExchangeSectorPositions X k.val) (z : Σ s, Fin (k.val s)) : X (a (e z)) :=
    (exchangeFibresFin_species a k ha z).symm ▸ x z.1 z.2
  have hm (z : Σ s, Fin (k.val s)) :
      MeasurePreserving (fun y : X z.1 ↦ (exchangeFibresFin_species a k ha z).symm ▸ y)
        (μ z.1) (μ (a (e z))) := by
    have h (s t : S) (h : s = t) :
        MeasurePreserving (fun y : X s ↦ h ▸ y) (μ s) (μ t) := by
      subst t
      exact MeasurePreserving.id _
    exact h _ _ _
  have hF : Measurable F := Measurable.of_eval fun z ↦ (hm z).measurable.comp
    ((measurable_pi_apply z.2).comp (measurable_pi_apply z.1))
  refine ⟨hF, (Measure.pi_eq fun r hr ↦ ?_).symm⟩
  rw [Measure.map_apply hF (MeasurableSet.univ_pi hr)]
  let R (s : S) (j : Fin (k.val s)) : Set (X s) :=
    (fun y ↦ (exchangeFibresFin_species a k ha ⟨s, j⟩).symm ▸ y) ⁻¹' r ⟨s, j⟩
  have hR (s : S) (j : Fin (k.val s)) : MeasurableSet (R s j) :=
    (hm ⟨s, j⟩).measurable (hr ⟨s, j⟩)
  have hPre : F ⁻¹' Set.univ.pi r = Set.univ.pi (fun s ↦ Set.univ.pi (R s)) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_univ_pi]
    exact ⟨fun hx s j ↦ hx ⟨s, j⟩, fun hx z ↦ hx z.1 z.2⟩
  rw [hPre, exchangeSectorMeasure, Measure.pi_pi, Fintype.prod_sigma]
  refine Finset.prod_congr rfl (fun s _ ↦ ?_)
  rw [Measure.pi_pi]
  exact Finset.prod_congr rfl (fun j _ ↦ (hm ⟨s, j⟩).measure_preimage (hr ⟨s, j⟩).nullMeasurableSet)

theorem measurePreserving_exchangeJoinSector (a : I → S)
    (k : ExchangeOccupations S (Fintype.card I)) (ha : exchangeOccupation a = k) :
    MeasurePreserving (exchangeJoinSector a k ha) (exchangeSectorMeasure μ k.val)
      (Measure.pi fun i ↦ μ (a i)) :=
  (measurePreserving_piCongrLeft (fun i ↦ μ (a i)) (exchangeFibresFin a k ha)).comp
    (measurePreserving_exchangeFlatten μ a k ha)

/-- Change the coordinates of one assignment to the grouped lists. -/
def exchangeGroupSector (a : I → S) (k : ExchangeOccupations S (Fintype.card I))
    (ha : exchangeOccupation a = k) : ExchangeAssignmentL2 μ a →ₗᵢ[ℂ] ExchangeSectorL2 μ k.val :=
  Lp.compMeasurePreservingₗᵢ ℂ _ (measurePreserving_exchangeJoinSector μ a k ha)

/-- Relabel the particle coordinates, transporting each position only within
its species' position space. -/
def exchangeRelabelPositions (a b : I → S) (p : Equiv.Perm I) (hp : b ∘ p = a)
    (x : ExchangeAssignmentPositions X b) : ExchangeAssignmentPositions X a :=
  fun i ↦ congrFun hp i ▸ x (p i)

omit [Fintype S] [DecidableEq S] in
theorem measurePreserving_exchangeRelabelPositions (a b : I → S) (p : Equiv.Perm I)
    (hp : b ∘ p = a) :
    MeasurePreserving (exchangeRelabelPositions a b p hp)
      (Measure.pi fun i ↦ μ (b i)) (Measure.pi fun i ↦ μ (a i)) := by
  subst a
  exact (measurePreserving_piCongrLeft (fun i ↦ μ (b i)) p).symm _

/-- Pull back one labelled wave along a species-compatible relabelling. -/
def exchangeRelabelL2 (a b : I → S) (p : Equiv.Perm I) (hp : b ∘ p = a) :
    ExchangeAssignmentL2 μ a →ₗᵢ[ℂ] ExchangeAssignmentL2 μ b :=
  Lp.compMeasurePreservingₗᵢ ℂ _ (measurePreserving_exchangeRelabelPositions μ a b p hp)

omit [DecidableEq S] in
private theorem measurePreserving_exchangeSectorPermute (k : S → ℕ)
    (q : ∀ s, Equiv.Perm (Fin (k s))) :
    MeasurePreserving (fun (x : ExchangeSectorPositions X k) s j ↦ x s (q s j))
      (exchangeSectorMeasure μ k) (exchangeSectorMeasure μ k) :=
  measurePreserving_pi _ _ (fun s ↦ (measurePreserving_piCongrLeft (fun _ ↦ μ s) (q s)).symm _)

/-- A relabelling entirely within the separated species lists. -/
def exchangeSectorPermuteL2 (k : S → ℕ) (q : ∀ s, Equiv.Perm (Fin (k s))) :
    ExchangeSectorL2 μ k →ₗᵢ[ℂ] ExchangeSectorL2 μ k :=
  Lp.compMeasurePreservingₗᵢ ℂ _ (measurePreserving_exchangeSectorPermute μ k q)

/-- The actual bosonic position space at the indicated numbers of each species. -/
def exchangeBosonicSector (k : S → ℕ) : Submodule ℂ (ExchangeSectorL2 μ k) :=
  ⨅ q : ∀ s, Equiv.Perm (Fin (k s)),
    ((exchangeSectorPermuteL2 μ k q).toLinearMap - LinearMap.id).ker

omit [DecidableEq S] in
theorem mem_exchangeBosonicSector (k : S → ℕ) (u : ExchangeSectorL2 μ k) :
    u ∈ exchangeBosonicSector μ k ↔ ∀ q, exchangeSectorPermuteL2 μ k q u = u := by
  simp [exchangeBosonicSector, sub_eq_zero]

/-- Bosonic waves before the positions are sorted into separate lists. -/
abbrev ExchangeLabelledWaves := lp (fun a : I → S ↦ ExchangeAssignmentL2 μ a) 2

def exchangeBosonicLabelled : Submodule ℂ (ExchangeLabelledWaves (I := I) μ) where
  carrier := {u | ∀ (a b : I → S) (p : Equiv.Perm I) (hp : b ∘ p = a),
    exchangeRelabelL2 μ a b p hp (u a) = u b}
  zero_mem' := by simp
  add_mem' := by
    intro u v hu hv a b p hp
    change exchangeRelabelL2 μ a b p hp (u a + v a) = u b + v b
    rw [map_add, hu a b p hp, hv a b p hp]
  smul_mem' := by
    intro c u hu a b p hp
    change exchangeRelabelL2 μ a b p hp (c • u a) = c • u b
    rw [map_smul, hu a b p hp]

private theorem norm_exchangeLabelled_eq_of_occupation
    (u : exchangeBosonicLabelled (I := I) μ) {a b : I → S}
    (h : exchangeOccupation a = exchangeOccupation b) : ‖u.val a‖ = ‖u.val b‖ := by
  obtain ⟨p, hp⟩ := exchangeOccupation_eq_iff.1 h.symm
  have hU := u.property
  change ∀ (a b : I → S) (p : Equiv.Perm I) (hp : b ∘ p = a),
    exchangeRelabelL2 μ a b p hp (u.val a) = u.val b at hU
  exact ((exchangeRelabelL2 μ a b p hp).norm_map (u.val a)).symm.trans
    (congrArg norm (hU a b p hp))

private theorem exchangeJoinSector_apply_equiv (a : I → S)
    (k : ExchangeOccupations S (Fintype.card I)) (ha : exchangeOccupation a = k)
    (x : ExchangeSectorPositions X k.val) (z : Σ s, Fin (k.val s)) :
    exchangeJoinSector a k ha x (exchangeFibresFin a k ha z) =
      (exchangeFibresFin_species a k ha z).symm ▸ x z.1 z.2 := by
  simp [exchangeJoinSector, MeasurableEquiv.coe_piCongrLeft]

private theorem exchangeGroupSector_mem (u : exchangeBosonicLabelled (I := I) μ)
    (a : I → S) (k : ExchangeOccupations S (Fintype.card I)) (ha : exchangeOccupation a = k) :
    exchangeGroupSector μ a k ha (u.val a) ∈ exchangeBosonicSector μ k.val := by
  rw [mem_exchangeBosonicSector]
  intro q
  let e := exchangeFibresFin a k ha
  let r : Equiv.Perm (Σ s, Fin (k.val s)) := Equiv.sigmaCongrRight q
  let p : Equiv.Perm I := e.symm.trans (r.trans e)
  have hp : a ∘ p = a := by
    funext i
    obtain ⟨z, rfl⟩ := e.surjective i
    change a (e (r (e.symm (e z)))) = a (e z)
    rw [e.symm_apply_apply]
    exact (exchangeFibresFin_species a k ha (r z)).trans (exchangeFibresFin_species a k ha z).symm
  let Q (x : ExchangeSectorPositions X k.val) : ExchangeSectorPositions X k.val :=
    fun s j ↦ x s (q s j)
  have hComp : exchangeJoinSector a k ha ∘ Q =
      exchangeRelabelPositions a a p hp ∘ exchangeJoinSector a k ha := by
    funext x i
    obtain ⟨z, rfl⟩ := e.surjective i
    have hP : p (e z) = e (r z) := by simp [p]
    change exchangeJoinSector a k ha (Q x) (e z) =
      congrFun hp (e z) ▸ exchangeJoinSector a k ha x (p (e z))
    have hJ (x' : ExchangeSectorPositions X k.val) (z' : Σ s, Fin (k.val s)) :
        HEq (exchangeJoinSector a k ha x' (e z')) (x' z'.1 z'.2) := by
      change HEq (exchangeJoinSector a k ha x' (exchangeFibresFin a k ha z')) _
      rw [exchangeJoinSector_apply_equiv, eqRec_eq_cast]
      exact cast_heq _ _
    have hAux : HEq (exchangeJoinSector a k ha x (p (e z)))
        (exchangeJoinSector a k ha x (e (r z))) := by rw [hP]
    have hSpecies : a (p (e z)) = a (e z) := congrFun hp (e z)
    have hCast : HEq (cast (congrArg X hSpecies) (exchangeJoinSector a k ha x (p (e z))))
        (exchangeJoinSector a k ha x (p (e z))) := cast_heq _ _
    simpa only [eqRec_eq_cast] using
      eq_of_heq ((hJ (Q x) z).trans (hCast.trans (hAux.trans (hJ x (r z)))).symm)
  have hLp (f g : ExchangeSectorPositions X k.val → ExchangeAssignmentPositions X a)
      (hf : MeasurePreserving f (exchangeSectorMeasure μ k.val) (Measure.pi fun i ↦ μ (a i)))
      (hg : MeasurePreserving g (exchangeSectorMeasure μ k.val) (Measure.pi fun i ↦ μ (a i)))
      (hfg : f = g) :
      Lp.compMeasurePreserving f hf (u.val a) = Lp.compMeasurePreserving g hg (u.val a) := by
    subst g
    rfl
  change Lp.compMeasurePreserving Q (measurePreserving_exchangeSectorPermute μ k.val q)
      (Lp.compMeasurePreserving _ (measurePreserving_exchangeJoinSector μ a k ha) (u.val a)) = _
  rw [← Lp.compMeasurePreserving_comp_apply,
    hLp _ _ _ ((measurePreserving_exchangeRelabelPositions μ a a p hp).comp
      (measurePreserving_exchangeJoinSector μ a k ha)) hComp,
    Lp.compMeasurePreserving_comp_apply]
  change exchangeGroupSector μ a k ha (exchangeRelabelL2 μ a a p hp (u.val a)) = _
  have hU : exchangeRelabelL2 μ a a p hp (u.val a) = u.val a := u.property a a p hp
  rw [hU]

private def exchangeOccupationRepresentative (k : ExchangeOccupations S (Fintype.card I)) : I → S :=
  (exchangeOccupation_surjective k).choose

private theorem exchangeOccupationRepresentative_spec (k : ExchangeOccupations S (Fintype.card I)) :
    exchangeOccupation (exchangeOccupationRepresentative k) = k :=
  (exchangeOccupation_surjective k).choose_spec

/-- The multispecies Hilbert sum at fixed total particle number. Each summand
has its own bosonic permutation symmetries on the chosen species tori. -/
abbrev ExchangeOccupationHilbertSum :=
  lp (fun k : ExchangeOccupations S (Fintype.card I) ↦ exchangeBosonicSector μ k.val) 2

private def exchangeReblockComponent (u : exchangeBosonicLabelled (I := I) μ)
    (k : ExchangeOccupations S (Fintype.card I)) : exchangeBosonicSector μ k.val :=
  let a := exchangeOccupationRepresentative k
  let ha := exchangeOccupationRepresentative_spec k
  (Real.sqrt (Fintype.card (ExchangeOccupationFiber k))) •
    ⟨exchangeGroupSector μ a k ha (u.val a), exchangeGroupSector_mem μ u a k ha⟩

private theorem norm_sq_exchangeReblockComponent (u : exchangeBosonicLabelled (I := I) μ)
    (k : ExchangeOccupations S (Fintype.card I)) :
    ‖exchangeReblockComponent μ u k‖ ^ 2 =
      ∑ a : ExchangeOccupationFiber k, ‖u.val a.val‖ ^ 2 := by
  let a := exchangeOccupationRepresentative k
  let ha := exchangeOccupationRepresentative_spec k
  have hNorm : ∀ b : ExchangeOccupationFiber k, ‖u.val b.val‖ = ‖u.val a‖ :=
    fun b ↦ norm_exchangeLabelled_eq_of_occupation μ u (b.property.trans ha.symm)
  rw [show (∑ b : ExchangeOccupationFiber k, ‖u.val b.val‖ ^ 2) =
      ∑ _ : ExchangeOccupationFiber k, ‖u.val a‖ ^ 2 from
      Finset.sum_congr rfl fun b _ ↦ congrArg (· ^ (2 : ℕ)) (hNorm b)]
  simp only [exchangeReblockComponent, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt (Nat.cast_nonneg _),
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  change (Fintype.card (ExchangeOccupationFiber k) : ℝ) *
    ‖exchangeGroupSector μ a k ha (u.val a)‖ ^ 2 = _
  rw [LinearIsometry.norm_map]

/-- Sort a bosonic labelled wave into its actual bosonic occupation sectors.
The factor in each component is the square root of its multinomial orbit
size, so the total Hilbert norm is preserved. -/
def exchangeBosonicReblock :
    exchangeBosonicLabelled (I := I) μ →ₗᵢ[ℂ] ExchangeOccupationHilbertSum (I := I) μ where
  toLinearMap :=
    { toFun := fun u ↦ ⟨exchangeReblockComponent μ u, Memℓp.all _⟩
      map_add' := by
        intro u v
        apply lp.ext
        funext k
        apply Subtype.ext
        let a := exchangeOccupationRepresentative k
        let ha := exchangeOccupationRepresentative_spec k
        let c := Real.sqrt (Fintype.card (ExchangeOccupationFiber k))
        change c • exchangeGroupSector μ a k ha (u.val a + v.val a) =
          c • exchangeGroupSector μ a k ha (u.val a) + c • exchangeGroupSector μ a k ha (v.val a)
        rw [map_add, smul_add]
      map_smul' := by
        intro c u
        apply lp.ext
        funext k
        apply Subtype.ext
        let a := exchangeOccupationRepresentative k
        let ha := exchangeOccupationRepresentative_spec k
        let w := Real.sqrt (Fintype.card (ExchangeOccupationFiber k))
        change w • exchangeGroupSector μ a k ha (c • u.val a) =
          c • (w • exchangeGroupSector μ a k ha (u.val a))
        rw [map_smul, smul_comm] }
  norm_map' := by
    intro u
    classical
    let v : ExchangeOccupationHilbertSum (I := I) μ :=
      ⟨exchangeReblockComponent μ u, Memℓp.all _⟩
    change ‖v‖ = ‖u‖
    have hv := lp.norm_rpow_eq_tsum (p := (2 : ℝ≥0∞)) (by norm_num) v
    have hu := lp.norm_rpow_eq_tsum (p := (2 : ℝ≥0∞)) (by norm_num) u.val
    simp only [ENNReal.toReal_ofNat, Real.rpow_two] at hv hu
    have hSq : ‖v‖ ^ 2 = ‖u.val‖ ^ 2 := by
      rw [hv, hu, tsum_fintype, tsum_fintype]
      have h v' : v v' = exchangeReblockComponent μ u v' := rfl
      simp_rw [h, norm_sq_exchangeReblockComponent]
      let e := Equiv.sigmaFiberEquiv (exchangeOccupation (I := I) (S := S))
      let f (a : I → S) := ‖u.val a‖ ^ 2
      calc
        _ = ∑ z, f (e z) := (Fintype.sum_sigma (fun z ↦ f (e z))).symm
        _ = _ := e.sum_comp f
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 hSq

/-- The squared norm in a reblocked sector is exactly the probability mass
of its species assignments in the labelled representation. -/
theorem exchangeBosonicReblock_sector_mass (u : exchangeBosonicLabelled (I := I) μ)
    (k : ExchangeOccupations S (Fintype.card I)) :
    ‖exchangeBosonicReblock μ u k‖ ^ 2 = ∑ a : ExchangeOccupationFiber k, ‖u.val a.val‖ ^ 2 :=
  norm_sq_exchangeReblockComponent μ u k

/-- Summing all output species counts on the reblocked wave preserves
the total particle number of the input sector. -/
theorem exchangeBosonicReblock_totalNumber (u : exchangeBosonicLabelled (I := I) μ) :
    (∑ k : ExchangeOccupations S (Fintype.card I),
      ∑ s, (k.val s : ℝ) * ‖exchangeBosonicReblock μ u k‖ ^ 2) =
        (Fintype.card I : ℝ) * ‖u‖ ^ 2 := by
  classical
  have h (k : ExchangeOccupations S (Fintype.card I)) :
      (∑ s, (k.val s : ℝ) * ‖exchangeBosonicReblock μ u k‖ ^ 2) =
        (Fintype.card I : ℝ) * ‖exchangeBosonicReblock μ u k‖ ^ 2 := by
    rw [← Finset.sum_mul, ← Nat.cast_sum, k.property]
  simp_rw [h, ← Finset.mul_sum]
  have hNorm := lp.norm_rpow_eq_tsum (p := (2 : ℝ≥0∞)) (by norm_num)
    (exchangeBosonicReblock μ u)
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, tsum_fintype] at hNorm
  exact congrArg (fun x : ℝ ↦ (Fintype.card I : ℝ) * x)
    (hNorm.symm.trans (congrArg (· ^ (2 : ℕ)) ((exchangeBosonicReblock μ).norm_map u)))

/-- Labelled bosonic waves summed over the total particle number. -/
abbrev ExchangeLabelledBosonicFock :=
  lp (fun n : ℕ ↦ exchangeBosonicLabelled (I := Fin n) μ) 2

/-- The Fock sum of the regrouped bosonic occupation sectors. -/
abbrev ExchangeOccupationFock :=
  lp (fun n : ℕ ↦ ExchangeOccupationHilbertSum (I := Fin n) μ) 2

set_option maxHeartbeats 700000 in
/-- The occupation-sector map on the full Fock sum, with the original
total-number label preserved. -/
def exchangeBosonicFockReblock :
    ExchangeLabelledBosonicFock μ →ₗᵢ[ℂ] ExchangeOccupationFock μ := by
  let T : ExchangeLabelledBosonicFock μ →L[ℂ] ExchangeOccupationFock μ :=
    lp.mapCLM 2 (fun n ↦ (exchangeBosonicReblock (I := Fin n) μ).toContinuousLinearMap) zero_le_one
      (fun n ↦ ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun u ↦ by simp))
  refine ⟨T.toLinearMap, fun u ↦ ?_⟩
  change ‖T u‖ = ‖u‖
  have hOut := lp.norm_rpow_eq_tsum (p := (2 : ℝ≥0∞)) (by norm_num) (T u)
  have hIn := lp.norm_rpow_eq_tsum (p := (2 : ℝ≥0∞)) (by norm_num) u
  simp only [ENNReal.toReal_ofNat, Real.rpow_two] at hOut hIn
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1
  rw [hOut, hIn]
  apply tsum_congr
  intro n
  change ‖exchangeBosonicReblock (I := Fin n) μ (u n)‖ ^ 2 = ‖u n‖ ^ 2
  rw [LinearIsometry.norm_map]

end Positions

end
end BoseEinstein
