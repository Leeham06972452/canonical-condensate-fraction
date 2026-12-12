import Mathlib

/-!
# Bad blocks and binary witnesses

A block is bad when it has two separated bad children. Iterating this
condition gives a binary tree of distinct bad fine sites. The bound uses
a union over possible witnesses and works under joint bad-site bounds.
-/

namespace BoseEinstein

open MeasureTheory
open scoped ENNReal

namespace BadBlock

variable {ι : Type}

abbrev Address (ι : Type) (depth : ℕ) := Fin depth → ι

def IsBad (separated : ι → ι → Prop) :
    (depth : ℕ) → (Address ι depth → Prop) → Prop
  | 0, bad => bad (fun i ↦ Fin.elim0 i)
  | depth + 1, bad =>
    ∃ x y, separated x y ∧ IsBad separated depth (fun p ↦ bad (Fin.cons x p)) ∧
      IsBad separated depth (fun p ↦ bad (Fin.cons y p))

/-- A choice of two children at each internal node. -/
def Witness (ι : Type) : ℕ → Type
  | 0 => Unit
  | depth + 1 => (ι × ι) × Witness ι depth × Witness ι depth

instance [Fintype ι] (depth : ℕ) : Fintype (Witness ι depth) := by
  induction depth with
  | zero => exact (inferInstance : Fintype Unit)
  | succ depth ih =>
    let _ : Fintype (Witness ι depth) := ih
    exact (inferInstance : Fintype ((ι × ι) × Witness ι depth × Witness ι depth))

def Witness.Valid (separated : ι → ι → Prop) : {depth : ℕ} → Witness ι depth → Prop
  | 0, _ => True
  | _ + 1, ((x, y), f, g) => separated x y ∧ f.Valid separated ∧ g.Valid separated

/-- The fine site obtained by reading the choices of left and right
children on the branch. -/
def Witness.address : {depth : ℕ} → Witness ι depth → Address Bool depth → Address ι depth
  | 0, _, _ => fun i ↦ Fin.elim0 i
  | _ + 1, ((x, y), f, g), p =>
    if p 0 then Fin.cons y (g.address (Fin.tail p)) else Fin.cons x (f.address (Fin.tail p))

private theorem allBad_iff {depth : ℕ} (x y : ι) (f g : Witness ι depth)
    (bad : Address ι (depth + 1) → Prop) :
    (∀ p, bad ((show Witness ι (depth + 1) from ((x, y), f, g)).address p)) ↔
      (∀ p, bad (Fin.cons x (f.address p))) ∧ (∀ p, bad (Fin.cons y (g.address p))) := by
  constructor
  · intro h
    exact ⟨fun p ↦ by simpa [Witness.address] using h (Fin.cons false p),
      fun p ↦ by simpa [Witness.address] using h (Fin.cons true p)⟩
  · rintro ⟨h₀, h₁⟩ p
    cases h : p 0 <;> simpa [Witness.address, h] using
      (show bad (if p 0 then Fin.cons y (g.address (Fin.tail p)) else
          Fin.cons x (f.address (Fin.tail p))) by
        rw [h]
        first | exact h₀ (Fin.tail p) | exact h₁ (Fin.tail p))

theorem isBad_iff_exists_witness (separated : ι → ι → Prop) (depth : ℕ)
    (bad : Address ι depth → Prop) :
    IsBad separated depth bad ↔ ∃ w : Witness ι depth, w.Valid separated ∧ ∀ p, bad (w.address p) := by
  induction depth with
  | zero =>
    exact ⟨fun h ↦ ⟨(), trivial, fun _ ↦ h⟩, fun ⟨w, _, h⟩ ↦ h (fun i ↦ Fin.elim0 i)⟩
  | succ depth ih =>
    constructor
    · rintro ⟨x, y, hsep, h₀, h₁⟩
      obtain ⟨f, hf, hf'⟩ := (ih _).1 h₀
      obtain ⟨g, hg, hg'⟩ := (ih _).1 h₁
      exact ⟨((x, y), f, g), ⟨hsep, hf, hg⟩, (allBad_iff x y f g bad).2 ⟨hf', hg'⟩⟩
    · rintro ⟨⟨⟨x, y⟩, f, g⟩, ⟨hsep, hf, hg⟩, h⟩
      obtain ⟨h₀, h₁⟩ := (allBad_iff x y f g bad).1 h
      exact ⟨x, y, hsep, (ih _).2 ⟨f, hf, h₀⟩, (ih _).2 ⟨g, hg, h₁⟩⟩

theorem Witness.address_injective {separated : ι → ι → Prop}
    (hneq : ∀ {x y}, separated x y → x ≠ y) {depth : ℕ} {w : Witness ι depth}
    (hw : w.Valid separated) : Function.Injective w.address := by
  induction depth with
  | zero => intro p q _; ext i; exact Fin.elim0 i
  | succ depth ih =>
    rcases w with ⟨⟨x, y⟩, f, g⟩
    obtain ⟨hxy, hf, hg⟩ := hw
    intro p q hpq
    have hp : ((show Witness ι (depth + 1) from ((x, y), f, g)).address p) 0 =
        ((show Witness ι (depth + 1) from ((x, y), f, g)).address q) 0 :=
      congrFun hpq 0
    have hp0 : p 0 = q 0 := by
      cases ha : p 0 <;> cases hb : q 0 <;>
        simp [Witness.address, ha, hb, hneq hxy, (hneq hxy).symm] at hp ⊢
    have htail := congrArg (fun s : Address ι (depth + 1) ↦ Fin.tail s) hpq
    have hpeq : Fin.tail p = Fin.tail q := by
      cases hp' : p 0
      · apply ih hf
        simpa [Witness.address, hp', ← hp0] using htail
      · apply ih hg
        simpa [Witness.address, hp', ← hp0] using htail
    exact (Fin.cons_self_tail p).symm.trans (by rw [hp0, hpeq, Fin.cons_self_tail])

private theorem witness_card [Fintype ι] (depth : ℕ) :
    Fintype.card (Witness ι depth) = (Fintype.card ι ^ 2) ^ (2 ^ depth - 1) := by
  induction depth with
  | zero => simp [Witness]
  | succ depth ih =>
    change Fintype.card ((ι × ι) × Witness ι depth × Witness ι depth) = _
    simp only [Fintype.card_prod, ih]
    let C := Fintype.card ι ^ 2
    have htwo : 0 < (2 : ℕ) ^ depth := by positivity
    calc
      _ = C * (C ^ (2 ^ depth - 1) * C ^ (2 ^ depth - 1)) := by simp only [C, pow_two]
      _ = C ^ (1 + (2 ^ depth - 1) + (2 ^ depth - 1)) := by
        rw [pow_add, pow_add, pow_one, mul_assoc]
      _ = _ := congrArg (fun m : ℕ ↦ C ^ m) (by rw [pow_succ]; omega)

theorem Witness.card_leaves [Fintype ι] {separated : ι → ι → Prop}
    (hneq : ∀ {x y}, separated x y → x ≠ y) {depth : ℕ} {w : Witness ι depth}
    (hw : w.Valid separated) :
    Nat.card (Set.range w.address) = 2 ^ depth := by
  rw [← Nat.card_congr (Equiv.ofInjective _ (Witness.address_injective hneq hw))]
  simp [Nat.card_eq_fintype_card]

theorem measure_isBad_le {Ω : Type*} [MeasurableSpace Ω] [Fintype ι] (μ : Measure Ω)
    (depth : ℕ) (separated : ι → ι → Prop) (bad : Ω → Address ι depth → Prop)
    (p : ℝ≥0∞)
    (h : ∀ w : Witness ι depth, w.Valid separated → μ {ω | ∀ q, bad ω (w.address q)} ≤ p ^ (2 ^ depth)) :
    μ {ω | IsBad separated depth (bad ω)} ≤ ((Fintype.card ι : ℝ≥0∞) ^ 2) ^ (2 ^ depth - 1) * p ^ (2 ^ depth) := by
  let E (w : Witness ι depth) : Set Ω := {ω | w.Valid separated ∧ ∀ q, bad ω (w.address q)}
  have hset : {ω | IsBad separated depth (bad ω)} = ⋃ w, E w := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, E, isBad_iff_exists_witness]
  have hE (w : Witness ι depth) : μ (E w) ≤ p ^ (2 ^ depth) := by
    by_cases hw : w.Valid separated
    · simpa only [E, hw, true_and] using h w hw
    · simp only [E, hw, false_and, Set.ofPred_false, measure_empty, zero_le]
  rw [hset]
  calc
    μ (⋃ w, E w) ≤ ∑' w, μ (E w) := measure_iUnion_le _
    _ ≤ ∑' _ : Witness ι depth, p ^ (2 ^ depth) := ENNReal.tsum_le_tsum hE
    _ = _ := by rw [tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      witness_card, Nat.cast_pow, Nat.cast_pow]

/-- A simultaneous bad-block bound for a prescribed family of blocks.
The hypothesis bounds the joint badness of the leaves of one witness in
each block. It permits correlations between the blocks. -/
theorem measure_forall_isBad_le {Ω J : Type*} [MeasurableSpace Ω] [Fintype ι]
    [Fintype J] (μ : Measure Ω) (depth : ℕ) (separated : ι → ι → Prop)
    (bad : Ω → J → Address ι depth → Prop) (p : ℝ≥0∞)
    (h : ∀ w : J → Witness ι depth, (∀ j, (w j).Valid separated) →
      μ {ω | ∀ j q, bad ω j ((w j).address q)} ≤ p ^ (2 ^ depth * Fintype.card J)) :
    μ {ω | ∀ j, IsBad separated depth (bad ω j)} ≤
      ((((Fintype.card ι : ℝ≥0∞) ^ 2) ^ (2 ^ depth - 1)) * p ^ (2 ^ depth)) ^
        Fintype.card J := by
  classical
  let E (w : J → Witness ι depth) : Set Ω :=
    {ω | (∀ j, (w j).Valid separated) ∧ ∀ j q, bad ω j ((w j).address q)}
  have hSet : {ω | ∀ j, IsBad separated depth (bad ω j)} = ⋃ w, E w := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, E]
    constructor
    · intro hBad
      choose w hw hLeaves using fun j ↦ (isBad_iff_exists_witness separated depth (bad ω j)).1 (hBad j)
      exact ⟨w, hw, hLeaves⟩
    · rintro ⟨w, hValid, hLeaves⟩ j
      exact (isBad_iff_exists_witness separated depth (bad ω j)).2 ⟨w j, hValid j, hLeaves j⟩
  have hE (w : J → Witness ι depth) : μ (E w) ≤ p ^ (2 ^ depth * Fintype.card J) := by
    by_cases hw : ∀ j, (w j).Valid separated
    · have hEq : E w = {ω | ∀ j q, bad ω j ((w j).address q)} :=
        Set.ext fun _ ↦ ⟨And.right, fun hLeaves ↦ ⟨hw, hLeaves⟩⟩
      rw [hEq]
      exact h w hw
    · simp only [E, hw, false_and, Set.ofPred_false, measure_empty, zero_le]
  rw [hSet]
  calc
    μ (⋃ w, E w) ≤ ∑' w, μ (E w) := measure_iUnion_le _
    _ ≤ ∑' _ : J → Witness ι depth, p ^ (2 ^ depth * Fintype.card J) := ENNReal.tsum_le_tsum hE
    _ = _ := by
      rw [tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        Fintype.card_fun, witness_card, Nat.cast_pow, Nat.cast_pow, Nat.cast_pow,
        mul_pow, pow_mul]

end BadBlock
end BoseEinstein
