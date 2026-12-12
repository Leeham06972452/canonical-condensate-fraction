import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.BigOperators.Group.List.Basic

/-!
# Finite normal ordering with scalar contractions

When an annihilation operator moves past a word of creation operators, it
either reaches the right end or contracts with a specific occurrence.
Recursing on the annihilation word gives an exact finite sum. The list of
terms keeps occurrences distinct even when the labels on them coincide.
-/

namespace BoseEinstein.MarkedSegment

variable {A B S R : Type*} [CommSemiring S] [Semiring R] [Algebra S R]

/-- The ordered product associated to a word of operator labels. -/
def operatorWord {I : Type*} (op : I → R) (ls : List I) : R := (ls.map op).prod

@[simp]
theorem operatorWord_nil {I : Type*} (op : I → R) : operatorWord op [] = 1 := rfl

@[simp]
theorem operatorWord_cons {I : Type*} (op : I → R) (x : I) (ls : List I) :
    operatorWord op (x :: ls) = op x * operatorWord op ls := rfl

/-- Contract with one occurrence of a creator, preserving the order
of all other creators. The first term deletes the head of the word.
Every remaining term deletes an occurrence from the tail. -/
def singleContractions (C : A → B → S) (a : A) : List B → List (S × List B)
  | [] => []
  | b :: bs => (C a b, bs) :: (singleContractions C a bs).map fun t ↦ (t.1, b :: t.2)

omit [CommSemiring S] in
@[simp]
theorem singleContractions_length (C : A → B → S) (a : A) (bs : List B) :
    (singleContractions C a bs).length = bs.length := by
  induction bs with
  | nil => rfl
  | cons b bs ih => simp [singleContractions, ih]

private theorem sum_map_mul_left {I : Type*} (ls : List I) (f : I → R) (r : R) :
    (ls.map fun x ↦ r * f x).sum = r * (ls.map f).sum := by
  induction ls with
  | nil => simp
  | cons x xs ih => simp [ih, mul_add]

private theorem sum_map_mul_right {I : Type*} (ls : List I) (f : I → R) (r : R) :
    (ls.map fun x ↦ f x * r).sum = (ls.map f).sum * r := by
  induction ls with
  | nil => simp
  | cons x xs ih => simp [ih, add_mul]

private theorem sum_map_smul {I : Type*} (ls : List I) (f : I → R) (r : S) :
    (ls.map fun x ↦ r • f x).sum = r • (ls.map f).sum := by
  induction ls with
  | nil => simp
  | cons x xs ih => simp [ih, smul_add]

variable (ann : A → R) (cre : B → R) (C : A → B → S)

/-- The one-annihilator contraction identity. A term is included for
each creator position, with its own scalar factor. -/
theorem annihilate_operatorWord
    (hcomm : ∀ a b, ann a * cre b = cre b * ann a + C a b • (1 : R))
    (a : A) (bs : List B) :
    ann a * operatorWord cre bs =
      operatorWord cre bs * ann a +
        ((singleContractions C a bs).map fun t ↦ t.1 • operatorWord cre t.2).sum := by
  induction bs with
  | nil => simp [singleContractions]
  | cons b bs ih =>
    let T := ((singleContractions C a bs).map fun t ↦ t.1 • operatorWord cre t.2).sum
    have htail :
        (((singleContractions C a bs).map fun t ↦ (t.1, b :: t.2)).map
          (fun t ↦ t.1 • operatorWord cre t.2)).sum = cre b * T := by
      rw [List.map_map]
      change ((singleContractions C a bs).map
        (fun t ↦ t.1 • operatorWord cre (b :: t.2))).sum = _
      simp only [operatorWord_cons, ← mul_smul_comm, sum_map_mul_left, T]
    calc
      _ = (cre b * ann a + C a b • (1 : R)) * operatorWord cre bs := by
        rw [operatorWord_cons, ← mul_assoc, hcomm]
      _ = operatorWord cre (b :: bs) * ann a +
          (C a b • operatorWord cre bs + cre b * T) := by
        rw [add_mul, mul_assoc, smul_mul_assoc, one_mul, ih, mul_add, operatorWord_cons]
        dsimp only [T]
        ac_rfl
      _ = _ := by
        unfold singleContractions
        rw [List.map_cons, List.sum_cons, htail]

/-- A normally ordered term with its scalar contraction weight and
the unmatched creator and annihilator words. -/
structure WickTerm (S A B : Type*) where
  coefficient : S
  creators : List B
  annihilators : List A

/-- Evaluate a normally ordered term in the operator algebra. -/
def WickTerm.value (t : WickTerm S A B) : R :=
  t.coefficient • (operatorWord cre t.creators * operatorWord ann t.annihilators)

/-- Order a new annihilator to the right of the unmatched creators.
The head is its unmatched term. The remaining terms contract it
with each unmatched creator position in turn. -/
def orderOne (C : A → B → S) (a : A) (t : WickTerm S A B) : List (WickTerm S A B) :=
  ⟨t.coefficient, t.creators, a :: t.annihilators⟩ ::
    (singleContractions C a t.creators).map fun c ↦
      ⟨t.coefficient * c.1, c.2, t.annihilators⟩

theorem sum_value_orderOne
    (hcomm : ∀ a b, ann a * cre b = cre b * ann a + C a b • (1 : R))
    (a : A) (t : WickTerm S A B) :
    ((orderOne C a t).map (WickTerm.value ann cre)).sum = ann a * t.value ann cre := by
  let P := operatorWord cre t.creators
  let Q := operatorWord ann t.annihilators
  let values (c : S × List B) := c.1 • operatorWord cre c.2
  let T := ((singleContractions C a t.creators).map values).sum
  have hfactor (c : S × List B) :
      (t.coefficient * c.1) • (operatorWord cre c.2 * Q) =
        t.coefficient • (values c * Q) := by
    simp only [mul_smul, values, smul_mul_assoc]
  calc
    _ = t.coefficient • (P * (ann a * Q)) +
        ((singleContractions C a t.creators).map fun c ↦
          (t.coefficient * c.1) • (operatorWord cre c.2 * Q)).sum := by
      rw [orderOne, List.map_cons, List.sum_cons, List.map_map]
      rfl
    _ = t.coefficient • (P * (ann a * Q)) +
        t.coefficient • (T * Q) := by
      rw [List.map_congr_left (fun c _ ↦ hfactor c), sum_map_smul, sum_map_mul_right]
    _ = _ := by
      rw [← smul_add, ← mul_assoc P, ← add_mul]
      change t.coefficient • ((operatorWord cre t.creators * ann a + T) * Q) =
        ann a * (t.coefficient • (P * Q))
      rw [← annihilate_operatorWord ann cre C hcomm, mul_assoc, mul_smul_comm]

/-- Enumerate every sequence of Wick contractions, retaining one
list entry per sequence of position choices. -/
def wickTerms (C : A → B → S) : List A → List B → List (WickTerm S A B)
  | [], bs => [⟨1, bs, []⟩]
  | a :: as, bs => (wickTerms C as bs).flatMap (orderOne C a)

private theorem sum_map_flatMap {I J : Type*} (ls : List I) (terms : I → List J) (val : J → R) :
    ((ls.flatMap terms).map val).sum = (ls.map fun x ↦ ((terms x).map val).sum).sum := by
  induction ls with
  | nil => rfl
  | cons x xs ih => simp [List.flatMap_cons, List.map_append, List.sum_append, ih]

/-- The exact finite normal-ordering expansion. This is applicable
to any common invariant domain on which the input operators satisfy
the given scalar commutator relation. -/
theorem sum_value_wickTerms
    (hcomm : ∀ a b, ann a * cre b = cre b * ann a + C a b • (1 : R))
    (as : List A) (bs : List B) :
    ((wickTerms C as bs).map (WickTerm.value ann cre)).sum =
      operatorWord ann as * operatorWord cre bs := by
  induction as with
  | nil => simp [wickTerms, WickTerm.value]
  | cons a as ih =>
    simp only [wickTerms, sum_map_flatMap, sum_value_orderOne ann cre C hcomm, sum_map_mul_left,
      ih, operatorWord_cons, mul_assoc]

end BoseEinstein.MarkedSegment
