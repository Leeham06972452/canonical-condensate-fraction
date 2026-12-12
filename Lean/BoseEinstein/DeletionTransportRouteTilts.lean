import BoseEinstein.DeletionTransportGibbsOverlapFromSites
import Mathlib.Data.Fin.Embedding

/-! # Edge target assignments along a simple route -/

namespace BoseEinstein

open MeasureTheory

noncomputable section

variable {A X : Type*} {m : ℕ}

/-- Change 1 keeps the initial label and gives each successor the preceding edge's target. -/
def deletionRouteChange1 (mark : Fin (m + 1) ↪ A) (f : A → X → ℝ) (t : Fin m → X → ℝ) :
    A → X → ℝ :=
  Function.extend (fun i ↦ mark (Fin.succ i)) t f

/-- Change 2 keeps the final label and gives each predecessor the succeeding edge's target. -/
def deletionRouteChange2 (mark : Fin (m + 1) ↪ A) (f : A → X → ℝ) (t : Fin m → X → ℝ) :
    A → X → ℝ :=
  Function.extend (fun i ↦ mark (Fin.castSucc i)) t f

@[simp] theorem deletionRouteChange1_succ (mark : Fin (m + 1) ↪ A)
    (f : A → X → ℝ) (t : Fin m → X → ℝ) (i : Fin m) :
    deletionRouteChange1 mark f t (mark i.succ) = t i :=
  (mark.injective.comp (Fin.succEmb m).injective).extend_apply t f i

@[simp] theorem deletionRouteChange2_castSucc (mark : Fin (m + 1) ↪ A)
    (f : A → X → ℝ) (t : Fin m → X → ℝ) (i : Fin m) :
    deletionRouteChange2 mark f t (mark i.castSucc) = t i :=
  (mark.injective.comp Fin.castSuccEmb.injective).extend_apply t f i

@[simp] theorem deletionRouteChange1_initial (mark : Fin (m + 1) ↪ A)
    (f : A → X → ℝ) (t : Fin m → X → ℝ) :
    deletionRouteChange1 mark f t (mark 0) = f (mark 0) :=
  Function.extend_apply' t f _ (fun ⟨i, hi⟩ ↦ i.succ_ne_zero (mark.injective hi))

@[simp] theorem deletionRouteChange2_final (mark : Fin (m + 1) ↪ A)
    (f : A → X → ℝ) (t : Fin m → X → ℝ) :
    deletionRouteChange2 mark f t (mark (Fin.last m)) = f (mark (Fin.last m)) :=
  Function.extend_apply' t f _ (fun ⟨i, hi⟩ ↦ i.castSucc_ne_last (mark.injective hi))

/-- A label outside the selected support is unchanged by Change 1. -/
theorem deletionRouteChange1_eq_base_of_notMem (mark : Fin (m + 1) ↪ A)
    (f : A → X → ℝ) (t : Fin m → X → ℝ) {a : A} (ha : a ∉ Finset.univ.map mark) :
    deletionRouteChange1 mark f t a = f a :=
  Function.extend_apply' t f a (fun ⟨i, hi⟩ ↦ ha (Finset.mem_map.mpr ⟨i.succ, Finset.mem_univ _, hi⟩))

/-- A label outside the selected support is unchanged by Change 2. -/
theorem deletionRouteChange2_eq_base_of_notMem (mark : Fin (m + 1) ↪ A)
    (f : A → X → ℝ) (t : Fin m → X → ℝ) {a : A} (ha : a ∉ Finset.univ.map mark) :
    deletionRouteChange2 mark f t a = f a :=
  Function.extend_apply' t f a (fun ⟨i, hi⟩ ↦ ha (Finset.mem_map.mpr ⟨i.castSucc, Finset.mem_univ _, hi⟩))

/-- After either anchored label is dropped, the remaining weights agree
when indexed by the edges of the route. -/
theorem deletionRouteChanges_eq_on_edges (mark : Fin (m + 1) ↪ A)
    (f : A → X → ℝ) (t : Fin m → X → ℝ) :
    (fun i : Fin m ↦ deletionRouteChange1 mark f t (mark i.succ)) =
      fun i : Fin m ↦ deletionRouteChange2 mark f t (mark i.castSucc) := by
  funext i
  simp

private theorem deletionRouteExtend_inherit {B : Type*} (e : B ↪ A)
    (f : A → X → ℝ) (t : B → X → ℝ) (P : A → (X → ℝ) → Prop)
    (hf : ∀ a, P a (f a)) (ht : ∀ i, P (e i) (t i)) (a : A) :
    P a (Function.extend e t f a) := by
  by_cases ha : ∃ i, e i = a
  · obtain ⟨i, rfl⟩ := ha
    rw [e.injective.extend_apply]
    exact ht i
  · rw [Function.extend_apply' t f a ha]
    exact hf a

/-- A property of the original and incident edge weights holds after either assignment. -/
theorem deletionRouteChanges_inherit (mark : Fin (m + 1) ↪ A)
    (f : A → X → ℝ) (t : Fin m → X → ℝ) (P : A → (X → ℝ) → Prop)
    (hf : ∀ a, P a (f a)) (hPred : ∀ i, P (mark i.castSucc) (t i))
    (hSucc : ∀ i, P (mark i.succ) (t i)) :
    (∀ a, P a (deletionRouteChange1 mark f t a)) ∧
      (∀ a, P a (deletionRouteChange2 mark f t a)) :=
  ⟨deletionRouteExtend_inherit ((Fin.succEmb m).trans mark) f t P hf hSucc,
    deletionRouteExtend_inherit (Fin.castSuccEmb.trans mark) f t P hf hPred⟩

/-- Pointwise domination at both endpoints of every edge passes to both changes. -/
theorem deletionRouteChanges_domination (mark : Fin (m + 1) ↪ A)
    (f : A → X → ℝ) (t : Fin m → X → ℝ) {G : ℝ} (hG : 1 ≤ G)
    (hf : ∀ a x, 0 ≤ f a x)
    (ht : ∀ i x, t i x ≤ G * f (mark i.castSucc) x ∧ t i x ≤ G * f (mark i.succ) x) :
    (∀ a x, deletionRouteChange1 mark f t a x ≤ G * f a x) ∧
      (∀ a x, deletionRouteChange2 mark f t a x ≤ G * f a x) :=
  deletionRouteChanges_inherit mark f t (fun a g ↦ ∀ x, g x ≤ G * f a x)
    (fun a x ↦ by simpa only [one_mul] using mul_le_mul_of_nonneg_right hG (hf a x))
    (fun i x ↦ (ht i x).1) (fun i x ↦ (ht i x).2)

variable [MeasurableSpace X]

/-- Measurability, unit mass, nonnegativity and a common pointwise cap are
preserved by both directed edge assignments. -/
theorem deletionRouteChanges_bounds (μ : Measure X) (mark : Fin (m + 1) ↪ A)
    (f : A → X → ℝ) (t : Fin m → X → ℝ) (M : ℝ)
    (hf : ∀ a, Measurable (f a) ∧ (∫ x, f a x ∂μ) = 1 ∧ (∀ x, 0 ≤ f a x) ∧ (∀ x, f a x ≤ M))
    (ht : ∀ i, Measurable (t i) ∧ (∫ x, t i x ∂μ) = 1 ∧ (∀ x, 0 ≤ t i x) ∧ (∀ x, t i x ≤ M)) :
    let g₁ := deletionRouteChange1 mark f t
    let g₂ := deletionRouteChange2 mark f t
    (∀ a, Measurable (g₁ a) ∧ (∫ x, g₁ a x ∂μ) = 1 ∧ (∀ x, 0 ≤ g₁ a x) ∧ (∀ x, g₁ a x ≤ M)) ∧
    (∀ a, Measurable (g₂ a) ∧ (∫ x, g₂ a x ∂μ) = 1 ∧ (∀ x, 0 ≤ g₂ a x) ∧ (∀ x, g₂ a x ≤ M)) :=
  deletionRouteChanges_inherit mark f t
    (fun _ g ↦ Measurable g ∧ (∫ x, g x ∂μ) = 1 ∧ (∀ x, 0 ≤ g x) ∧ (∀ x, g x ≤ M)) hf ht ht

/-- The bounds apply in any block coordinates, including the selected-label
coordinates used with `deletionLabelBlockTilts_unchanged`. -/
theorem deletionRouteChanges_gibbsBounds {J : Type*} {V : J → Type*}
    (μ : Measure X) (mark : Fin (m + 1) ↪ A) (f : A → X → ℝ) (t : Fin m → X → ℝ) (M : ℝ)
    (label : (j : J) → V j → A)
    (hf : ∀ a, Measurable (f a) ∧ (∫ x, f a x ∂μ) = 1 ∧ (∀ x, 0 ≤ f a x) ∧ (∀ x, f a x ≤ M))
    (ht : ∀ i, Measurable (t i) ∧ (∫ x, t i x ∂μ) = 1 ∧ (∀ x, 0 ≤ t i x) ∧ (∀ x, t i x ≤ M)) :
    DeletionGibbsUnaryBounds μ M (fun j a ↦ deletionRouteChange1 mark f t (label j a)) ∧
      DeletionGibbsUnaryBounds μ M (fun j a ↦ deletionRouteChange2 mark f t (label j a)) := by
  have hBounds (w : A → X → ℝ)
      (hw : ∀ a, Measurable (w a) ∧ (∫ x, w a x ∂μ) = 1 ∧ (∀ x, 0 ≤ w a x) ∧ (∀ x, w a x ≤ M)) :
      DeletionGibbsUnaryBounds μ M (fun j a ↦ w (label j a)) :=
    ⟨fun j a ↦ (hw (label j a)).1, fun j a ↦ (hw (label j a)).2.1,
      fun j a ↦ (hw (label j a)).2.2.1, fun j a ↦ ae_of_all _ (hw (label j a)).2.2.2⟩
  obtain ⟨h₁, h₂⟩ := deletionRouteChanges_bounds μ mark f t M hf ht
  exact ⟨hBounds _ h₁, hBounds _ h₂⟩

end
end BoseEinstein
