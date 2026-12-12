import BoseEinstein.ColdGraphEndpointCoding
import BoseEinstein.ColdGraphEndpointMultiplicity
import Mathlib.Data.Sym.Card

/-! # Exact cardinality and surjectivity of the cold graph coding -/

namespace BoseEinstein.MarkedSegment

noncomputable section

/-- The ordered bath lengths which fit inside the given degree. -/
abbrev ColdGraphFeasibleProfiles (m k : ℕ) :=
  {l : Fin m → Fin (k + 1) // (∑ j, (l j).val) ≤ k}

/-- Add the number of unused closed labels as one slack coordinate to
turn the inequality on the ordered lengths into an exact sum. -/
def coldGraphProfileSlackEquiv (m k : ℕ) :
    ColdGraphFeasibleProfiles m k ≃ {p : Fin (m + 1) → ℕ // (∑ i, p i) = k} where
  toFun l := ⟨Fin.cons (k - ∑ j, (l.val j).val) (fun j ↦ (l.val j).val), by
    rw [Fin.sum_univ_succ]
    exact Nat.sub_add_cancel l.property⟩
  invFun p := ⟨fun j ↦ ⟨p.val j.succ, by
      have h := Finset.single_le_sum (f := p.val) (fun i _ ↦ Nat.zero_le (p.val i))
        (Finset.mem_univ j.succ)
      rw [p.property] at h
      exact Nat.lt_succ_of_le h⟩, by
    have h := p.property
    rw [Fin.sum_univ_succ] at h
    change (∑ j : Fin m, p.val j.succ) ≤ k
    omega⟩
  left_inv l := by
    apply Subtype.ext
    funext j
    exact Fin.ext rfl
  right_inv p := by
    apply Subtype.ext
    funext i
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · have h := p.property
      rw [Fin.sum_univ_succ] at h
      change k - (∑ j : Fin m, p.val j.succ) = p.val 0
      omega
    · rfl

/-- The exact number of ordered bath length profiles, including the
zero lengths of the isolated bath labels. -/
theorem coldGraph_card_feasibleProfiles (m k : ℕ) :
    (by classical exact Fintype.card (ColdGraphFeasibleProfiles m k)) = (m + k).choose k := by
  classical
  let E := (coldGraphProfileSlackEquiv m k).trans (Sym.equivNatSumOfFintype (Fin (m + 1)) k).symm
  rw [Fintype.card_congr E, Sym.card_sym_eq_choose, Fintype.card_fin]
  congr 1
  omega

private theorem coldGraph_fixedProfile_card {m k : ℕ} (l : Fin m → Fin (k + 1)) :
    (by
      classical
      exact Fintype.card (Σ o : (Σ j : Fin m, Fin (l j).val) ↪ Fin k,
        Equiv.Perm {i : Fin k // i ∉ Set.range o})) =
    if (∑ j, (l j).val) ≤ k then k.factorial else 0 := by
  classical
  let S := (Σ j : Fin m, Fin (l j).val) ↪ Fin k
  let s := ∑ j, (l j).val
  by_cases h : s ≤ k
  · have hFactorial : (k - s).factorial * k.descFactorial s = k.factorial := Nat.factorial_mul_descFactorial h
    rw [ite_eq_left h, Fintype.card_sigma]
    have hSummand (o : S) : Fintype.card (Equiv.Perm {i : Fin k // i ∉ Set.range o}) = (k - s).factorial := by
      rw [Fintype.card_perm, coldGraph_card_closedComplement l o]
    simp only [hSummand, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [coldGraphStringSlotAssignments_card, mul_comm]
    exact hFactorial
  · rw [ite_eq_right h]
    let : IsEmpty S := coldGraph_isEmpty_stringAssignments l (Nat.lt_of_not_ge h)
    rw [Fintype.card_sigma]
    simp only [Finset.univ_eq_empty, Finset.sum_empty]

/-- The coding type has exactly the number of physical embeddings,
including all boundary cases with no bath labels or no marked labels. -/
theorem coldGraph_card_endpointData (m k : ℕ) :
    (by classical exact Fintype.card (ColdGraphEndpointData m k)) = (m + k).descFactorial k := by
  classical
  unfold ColdGraphEndpointData
  rw [Fintype.card_sigma]
  simp_rw [coldGraph_fixedProfile_card]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, ← Fintype.card_subtype]
  change Fintype.card (ColdGraphFeasibleProfiles m k) * k.factorial = _
  rw [coldGraph_card_feasibleProfiles, Nat.descFactorial_eq_factorial_mul_choose, mul_comm]

/-- Every feasible complete code is realized by a unique physical
embedding. The exact cardinality complements the checked decoding
identity for existing physical graphs. -/
theorem coldGraphEncode_bijective (m k : ℕ) :
    Function.Bijective (coldGraphEncode (m := m) (k := k)) := by
  classical
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  refine ⟨coldGraphEncode_injective, ?_⟩
  rw [Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin, coldGraph_card_endpointData]

def coldGraphEncodeEquiv (m k : ℕ) : (Fin k ↪ Fin (m + k)) ≃ ColdGraphEndpointData m k :=
  Equiv.ofBijective _ (coldGraphEncode_bijective m k)

end
end BoseEinstein.MarkedSegment
