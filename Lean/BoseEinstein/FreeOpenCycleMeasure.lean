import BoseEinstein.FreeOpenCycleMass
import BoseEinstein.TorusHeatConvolution

/-!
# The free open cycle measure in midpoint order

Tonelli's theorem puts the free cycle mass in the order of integration
used in the canonical open-path trace.
-/

namespace BoseEinstein

open MeasureTheory Set
open scoped ENNReal

noncomputable section

/-- The free half-period kernel product at the vertices of an open cycle. -/
def freeOpenCycleWeight (L : SideLength) (t : ℝ) (n : ℕ)
    (M : Fin (n + 1) → Torus L) (Y : Fin n → Torus L) (x y : Torus L) : ℝ≥0∞ :=
  ∏ i : Fin (n + 1),
    freeTorusHeatKernel L t (M i) (Fin.cons (α := fun _ ↦ Torus L) x Y i) *
    freeTorusHeatKernel L t (M i) (Fin.cons (α := fun _ ↦ Torus L) y Y (finRotate (n + 1) i))

private theorem measurable_openCycleWeight {α : Type*} [MeasurableSpace α] {K : α × α → ℝ≥0∞}
    (hK : Measurable K) (n : ℕ) :
    Measurable (fun q : (Fin (n + 1) → α) × ((Fin n → α) × (α × α)) ↦
      ∏ i : Fin (n + 1),
        K (q.1 i, Fin.cons (α := fun _ ↦ α) q.2.2.1 q.2.1 i) *
        K (q.1 i, Fin.cons (α := fun _ ↦ α) q.2.2.2 q.2.1 (finRotate (n + 1) i))) := by
  let P := (Fin (n + 1) → α) × ((Fin n → α) × (α × α))
  have hcons {f : P → α} (hf : Measurable f) (i : Fin (n + 1)) :
      Measurable (fun q : P ↦ Fin.cons (α := fun _ ↦ α) (f q) q.2.1 i) := by
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · simpa only [Fin.cons_zero] using hf
    · simpa only [Fin.cons_succ, Function.comp_def] using
        (measurable_pi_apply j).comp (measurable_snd.fst : Measurable (fun p : P ↦ p.2.1))
  apply Finset.measurable_fun_prod
  intro i _
  have hM : Measurable (fun q : P ↦ q.1 i) :=
    (measurable_pi_apply i).comp measurable_fst
  exact (hK.comp (hM.prodMk (hcons measurable_snd.snd.fst i))).mul
    (hK.comp (hM.prodMk (hcons measurable_snd.snd.snd (finRotate (n + 1) i))))

theorem measurable_freeOpenCycleWeight (L : SideLength) (t : ℝ) (n : ℕ) :
    Measurable (fun q : (Fin (n + 1) → Torus L) × ((Fin n → Torus L) × (Torus L × Torus L)) ↦
      freeOpenCycleWeight L t n q.1 q.2.1 q.2.2.1 q.2.2.2) :=
  measurable_openCycleWeight (measurable_freeTorusHeatKernel L t) n

private theorem lintegral_rotate_four {A B C D : Type*} [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSpace C] [MeasurableSpace D] (μA : Measure A) (μB : Measure B)
    (μC : Measure C) (μD : Measure D) [SFinite μA] [SFinite μB] [SFinite μC] [SFinite μD]
    (F : A → B → C → D → ℝ≥0∞)
    (hF : Measurable (fun p : A × (B × (C × D)) ↦ F p.1 p.2.1 p.2.2.1 p.2.2.2)) :
    (∫⁻ a, ∫⁻ b, ∫⁻ c, ∫⁻ d, F a b c d ∂μD ∂μC ∂μB ∂μA) =
    ∫⁻ b, ∫⁻ c, ∫⁻ d, ∫⁻ a, F a b c d ∂μA ∂μD ∂μC ∂μB := by
  let G (a : A) (p : B × (C × D)) := F a p.1 p.2.1 p.2.2
  have hG (a : A) : Measurable (G a) := hF.comp (measurable_const.prodMk measurable_id)
  calc
    _ = ∫⁻ a, ∫⁻ p, G a p ∂μB.prod (μC.prod μD) ∂μA := by
      apply lintegral_congr
      intro a
      rw [lintegral_prod (G a) (hG a).aemeasurable]
      apply lintegral_congr
      intro b
      have hB : Measurable (fun p : C × D ↦ F a b p.1 p.2) :=
        (hG a).comp (measurable_const.prodMk measurable_id)
      exact (lintegral_prod _ hB.aemeasurable).symm
    _ = ∫⁻ p, ∫⁻ a, G a p ∂μA ∂μB.prod (μC.prod μD) := lintegral_lintegral_swap hF.aemeasurable
    _ = _ := by
      have hP : Measurable (fun p : B × (C × D) ↦ ∫⁻ a, G a p ∂μA) :=
        hF.lintegral_prod_left'
      rw [lintegral_prod _ hP.aemeasurable]
      apply lintegral_congr
      intro b
      have hB : Measurable (fun p : C × D ↦ ∫⁻ a, F a b p.1 p.2 ∂μA) :=
        hP.comp (measurable_const.prodMk measurable_id)
      exact lintegral_prod _ hB.aemeasurable

private theorem lintegral_openCycle_reorder {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [SigmaFinite μ] (n : ℕ) (F : (Fin (n + 1) → α) → (Fin n → α) → α → α → ℝ≥0∞)
    (hF : Measurable (fun p : (Fin (n + 1) → α) × ((Fin n → α) × (α × α)) ↦
      F p.1 p.2.1 p.2.2.1 p.2.2.2)) :
    (∫⁻ M, ∫⁻ Y, ∫⁻ x, ∫⁻ y, F M Y x y ∂μ ∂μ
      ∂Measure.pi (fun _ : Fin n ↦ μ) ∂Measure.pi (fun _ : Fin (n + 1) ↦ μ)) =
    ∫⁻ x, ∫⁻ Y, ∫⁻ y, ∫⁻ M, F M Y x y
      ∂Measure.pi (fun _ : Fin (n + 1) ↦ μ) ∂μ ∂Measure.pi (fun _ : Fin n ↦ μ) ∂μ := by
  let ν := Measure.pi (fun _ : Fin (n + 1) ↦ μ)
  let η := Measure.pi (fun _ : Fin n ↦ μ)
  have h₀ : Measurable (fun p : (Fin n → α) × (α × α) ↦ ∫⁻ M, F M p.1 p.2.1 p.2.2 ∂ν) :=
    hF.lintegral_prod_left'
  have h₁ : Measurable (fun q : ((Fin n → α) × α) × α ↦ ∫⁻ M, F M q.1.1 q.1.2 q.2 ∂ν) :=
    h₀.comp (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd))
  have hG : Measurable (fun p : (Fin n → α) × α ↦ ∫⁻ y, ∫⁻ M, F M p.1 p.2 y ∂ν ∂μ) :=
    h₁.lintegral_prod_right'
  exact (lintegral_rotate_four ν η μ μ F hF).trans (lintegral_lintegral_swap hG.aemeasurable)

/-- The free open mass in the order in which the canonical trace integrates its halves. -/
theorem lintegral_freeOpenCycle_midpointOrder (L : SideLength) {t : ℝ} (ht : 0 < t) (n : ℕ) :
    (∫⁻ M : Fin (n + 1) → Torus L, ∫⁻ Y : Fin n → Torus L, ∫⁻ x : Torus L, ∫⁻ y : Torus L,
      freeOpenCycleWeight L t n M Y x y) = (volume : Measure (Torus L)) univ :=
  (lintegral_openCycle_reorder (volume : Measure (Torus L)) n (freeOpenCycleWeight L t n)
    (measurable_freeOpenCycleWeight L t n)).trans (lintegral_freeOpenCycle L ht n)


private theorem lintegral_openCycle_atEndpoints {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [SigmaFinite μ] {K : ℝ → α × α → ℝ≥0∞}
    (hK : ∀ t, Measurable (K t)) (hSymm : ∀ t x y, K t (x, y) = K t (y, x))
    (hComp : ∀ s t : ℝ, 0 < s → 0 < t → ∀ x y : α,
      (∫⁻ a, K s (x, a) * K t (a, y) ∂μ) = K (s + t) (x, y))
    {t : ℝ} (ht : 0 < t) (n : ℕ) (x y : α) :
    (∫⁻ M : Fin (n + 1) → α, ∫⁻ Y : Fin n → α,
        ∏ i : Fin (n + 1), K t (M i, Fin.cons (α := fun _ ↦ α) x Y i) *
          K t (M i, Fin.cons (α := fun _ ↦ α) y Y (finRotate (n + 1) i))
        ∂Measure.pi (fun _ : Fin n ↦ μ) ∂Measure.pi (fun _ : Fin (n + 1) ↦ μ)) =
      K ((n + 1 : ℕ) * (2 * t)) (x, y) := by
  let F (M : Fin (n + 1) → α) (Y : Fin n → α) := ∏ i : Fin (n + 1),
    K t (M i, Fin.cons (α := fun _ ↦ α) x Y i) *
      K t (M i, Fin.cons (α := fun _ ↦ α) y Y (finRotate (n + 1) i))
  let ν := Measure.pi (fun _ : Fin (n + 1) ↦ μ)
  let η := Measure.pi (fun _ : Fin n ↦ μ)
  have hxy : Measurable (fun _ : (Fin (n + 1) → α) × (Fin n → α) ↦ (x, y)) := measurable_const
  have hF : Measurable (Function.uncurry F) :=
    (measurable_openCycleWeight (hK t) n).comp
      (measurable_fst.prodMk (measurable_snd.prodMk hxy))
  have hJoin : joinedKernel μ (K t) = K (2 * t) := by
    funext p
    calc
      _ = ∫⁻ z, K t (p.1, z) * K t (z, p.2) ∂μ := by
        apply lintegral_congr
        intro z
        rw [hSymm t z p.1]
      _ = K (t + t) p := hComp t t ht ht p.1 p.2
      _ = _ := by rw [two_mul]
  calc
    _ = ∫⁻ Y, ∫⁻ M, F M Y ∂ν ∂η := lintegral_lintegral_swap hF.aemeasurable
    _ = ∫⁻ Y, openChainWeight (K (2 * t)) x
        (Fin.snoc (α := fun _ : Fin (n + 1) ↦ α) Y y) ∂η := by
      apply lintegral_congr
      intro Y
      change (∫⁻ M, F M Y ∂ν) = openChainWeight (K (2 * t)) x
        (Fin.snoc (α := fun _ : Fin (n + 1) ↦ α) Y y)
      rw [show (∫⁻ M, F M Y ∂ν) = openChainWeight (joinedKernel μ (K t)) x
        (Fin.snoc (α := fun _ : Fin (n + 1) ↦ α) Y y) from lintegral_openCycle_midpoints μ (hK t) n x Y y, hJoin]
    _ = _ := lintegral_openChainWeight_snoc μ hK hComp (by positivity) n x y

/-- At fixed endpoints the free opened cycle has the heat kernel at its full duration. -/
theorem lintegral_freeOpenCycle_atEndpoints (L : SideLength) {t : ℝ} (ht : 0 < t) (n : ℕ)
    (x y : Torus L) :
    (∫⁻ M : Fin (n + 1) → Torus L, ∫⁻ Y : Fin n → Torus L, freeOpenCycleWeight L t n M Y x y) =
      freeTorusHeatKernel L ((n + 1 : ℕ) * (2 * t)) x y :=
  lintegral_openCycle_atEndpoints (volume : Measure (Torus L)) (measurable_freeTorusHeatKernel L)
    (freeTorusHeatKernel_symm L) (fun _ _ hs hu ↦ lintegral_freeTorusHeatKernel_convolution L hs hu)
    ht n x y

end
end BoseEinstein
