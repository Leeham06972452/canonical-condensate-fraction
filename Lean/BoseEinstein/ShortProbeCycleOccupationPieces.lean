import BoseEinstein.OpenArmFlatPieceEndpoints
import BoseEinstein.ShortProbePinnedDiagonalRoot
import BoseEinstein.ZeroWindingCyclePath
import BoseEinstein.SoftPathSplit

/-! Exact occupation and phase coordinates for an equally cut singleton torus path. -/

namespace BoseEinstein

open MeasureTheory Set
open OAI.HardSphere OAI.HardSphere.Wiener
open OAI.HardSphere.PathCutoff (meshTime)
open scoped BigOperators

noncomputable section

theorem openArmPieceCoordinates_flatten_apply (b : Box) (n : ℕ) (p : OpenArmChainSample b n)
    (i : Fin (n + 1)) :
    openArmPieceCoordinates b n (openArmChainFlatten b n p).2 i = openArmChainPiece b n p i := by
  induction n with
  | zero =>
      have hi : i = 0 := Fin.ext (by have h := i.isLt; omega)
      subst i
      rfl
  | succ n ih =>
      let E := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 2) ↦ ConfigurationPath b.particles b.side) 0
      let q := openArmChainFlatten b n p.2.2
      let a := (p.2.1, openArmPieceCoordinates b n q.2)
      have hE := E.apply_symm_apply a
      refine Fin.cases ?_ (fun j ↦ ?_) i
      · exact congrArg Prod.fst hE
      · have h := congrArg (fun z ↦ z.2 j) hE
        change E.symm a ((0 : Fin (n + 2)).succAbove j) = _ at h
        change E.symm a j.succ = openArmChainPiece b n p.2.2 j
        simpa only [Fin.succAbove_zero] using h.trans (ih p.2.2 j)

theorem openArmChainPieceTime_replicate_eq_meshTime (d : {t : ℝ // 0 < t}) (n : ℕ)
    (i : Fin ((List.replicate n d).length + 1)) (s : Time) :
    openArmChainPieceTime d (List.replicate n d) i s = meshTime i s := by
  apply Subtype.ext
  have h := openArmChainPieceTime_physical d (List.replicate n d) i s
  rw [openArmChainDuration_replicate, openArmChainPieceElapsed_replicate] at h
  have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hd := d.property
  change (openArmChainPieceTime d (List.replicate n d) i s : ℝ) =
    ((i.val : ℝ) + s) / ((((List.replicate n d).length + 1 : ℕ)) : ℝ)
  have hN : ((((List.replicate n d).length + 1 : ℕ)) : ℝ) = (n : ℝ) + 1 := by simp
  calc
    _ = ((i.val : ℝ) + s) / ((n : ℝ) + 1) := by
      rw [eq_div_iff hpos.ne']
      apply mul_right_cancel₀ hd.ne'
      linear_combination h
    _ = _ := congrArg (fun a : ℝ ↦ ((i.val : ℝ) + s) / a) hN.symm

theorem shortProbePinnedAction_eq_cut_sum (L : SideLength) (d : {t : ℝ // 0 < t})
    (lengths : List {t : ℝ // 0 < t}) {f : Torus L → ℝ} (hf : Measurable f)
    {C : ℝ} (hC : ∀ x, ‖f x‖ ≤ C) (ω : ConfigurationPath 1 L) :
    let b : Box := ⟨1, L⟩
    shortProbePinnedAction L (openArmChainDuration d lengths).val f ω =
      ∑ i : Fin (lengths.length + 1), shortProbePinnedAction L (openArmPieceDuration d lengths i).val f
        (openArmChainPiece b lengths.length (openArmChainCut b d lengths ω) i) := by
  intro b
  induction lengths generalizing ω with
  | nil =>
      change shortProbePinnedAction L d.val f ω = ∑ _i : Fin 1, shortProbePinnedAction L d.val f ω
      rw [Fin.sum_univ_one]
  | cons first tail ih =>
      let r := openArmChainDuration d tail
      let u := subperiodCutTime first.val r.val first.property r.property
      let F (s : Time) := f (ω s 0)
      have hF : Measurable F := hf.comp ((continuous_apply 0).comp ω.continuous).measurable
      have hSplit := integral_time_split F hF (fun s ↦ hC (ω s 0)) u
      have hFirst : (first.val + r.val) * (u : ℝ) = first.val := by
        change (first.val + r.val) * (first.val / (first.val + r.val)) = first.val
        field_simp [ne_of_gt (add_pos first.property r.property)]
      have hSecond : (first.val + r.val) * (1 - (u : ℝ)) = r.val := by
        rw [mul_sub, mul_one, hFirst]
        ring
      let G (i : Fin (tail.length + 1 + 1)) :=
        shortProbePinnedAction L (openArmPieceDuration d (first :: tail) i).val f
          (openArmChainPiece b (first :: tail).length (openArmChainCut b d (first :: tail) ω) i)
      change _ = ∑ i, G i
      rw [Fin.sum_univ_succ G]
      change shortProbePinnedAction L (first.val + r.val) f ω =
        shortProbePinnedAction L first.val f (ω.comp (prefixTime u)) +
          ∑ i : Fin (tail.length + 1), shortProbePinnedAction L
            (openArmPieceDuration d tail i).val f (openArmChainPiece b tail.length
              (openArmChainCut b d tail (ω.comp (suffixTime u))) i)
      rw [← ih (ω.comp (suffixTime u))]
      change (first.val + r.val) * (∫ s : Time, F s) =
        first.val * (∫ s : Time, F (prefixTime u s)) + r.val * (∫ s : Time, F (suffixTime u s))
      rw [← hSplit, mul_add, ← mul_assoc, ← mul_assoc, hFirst, hSecond]

theorem shortProbePinnedAction_eq_equal_cut_sum (L : SideLength) (d : {t : ℝ // 0 < t})
    (n : ℕ) {f : Torus L → ℝ} (hf : Measurable f)
    {C : ℝ} (hC : ∀ x, ‖f x‖ ≤ C) (ω : ConfigurationPath 1 L) :
    shortProbePinnedAction L (((n : ℝ) + 1) * d.val) f ω =
      d.val * ∑ i : Fin ((List.replicate n d).length + 1), ∫ s : Time, f (ω (meshTime i s) 0) := by
  rw [← openArmChainDuration_replicate, shortProbePinnedAction_eq_cut_sum L d _ hf hC, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [openArmPieceDuration_replicate]
  unfold shortProbePinnedAction
  congr 1
  apply integral_congr_ae
  filter_upwards with s
  let b : Box := ⟨1, L⟩
  have hPiece := openArmChainPiece_apply_cut b d (List.replicate n d) ω i s
  rw [openArmChainPieceTime_replicate_eq_meshTime] at hPiece
  exact congrArg (fun x : Configuration b ↦ f (x 0)) hPiece

end
end BoseEinstein
