import BoseEinstein.ExchangeFillingNativeUpperSavings
import BoseEinstein.ExchangeFillingNativePlateauOccupation

/-! Native pair energy is read without loss after bosonic occupation reblocking. -/

namespace BoseEinstein

open Filter MeasureTheory Set
open scoped ENNReal Classical
noncomputable section

open private exchangeFibresFin exchangeFibresFin_species exchangeJoinSector_apply_equiv
  from BoseEinstein.ExchangeFillingFockReblockingWave
open private measurable_exchangeAssignmentInjection from BoseEinstein.ExchangeFillingSpeciesDisintegrationWave
open private measurePreserving_exchangeFillingNativeOfTagged_pi from BoseEinstein.ExchangeFillingNativeOccupationWave

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {L M : SideLength}

local instance nativePairOccupationFintype (n : ℕ) : Fintype (ExchangeOccupations (Option Bool) n) :=
  Fintype.ofFinite _
local notation "Species" => exchangeFillingOutputTorus L M
local notation "SpeciesVolume" => exchangeFillingOutputSpeciesVolume L M
local notation "Point" => ExchangeFillingChartPoint L M M
local notation "OutputVolume" => Measure.pi fun _ : ι ↦
  exchangeFillingWithSpectatorMeasure (localExchangeSumVolume L M) (volume : Measure (Torus M))

/-- Use a real weight on the selected species and zero on other arms. -/
def exchangeFillingNativeArmPairWeight (s : Option Bool)
    (w : Species s → Species s → ℝ) (x y : Point) : ℝ :=
  match s with
  | some false => match x, y with
    | .inl (.inl x), .inl (.inl y) => w x y
    | _, _ => 0
  | some true => match x, y with
    | .inl (.inr x), .inl (.inr y) => w x y
    | _, _ => 0
  | none => match x, y with
    | .inr x, .inr y => w x y
    | _, _ => 0

private theorem exchangeFillingNativeArmPairWeight_tag {s : Option Bool}
    (w : Species s → Species s → ℝ) (x y : Σ s, Species s) :
    exchangeFillingNativeArmPairWeight s w (exchangeFillingNativeOfTagged L M x)
      (exchangeFillingNativeOfTagged L M y) =
    if hx : x.1 = s then if hy : y.1 = s then w (hx ▸ x.2) (hy ▸ y.2) else 0 else 0 := by
  obtain ⟨sx, x⟩ := x
  obtain ⟨sy, y⟩ := y
  rcases s with (_ | (_ | _)) <;> rcases sx with (_ | (_ | _)) <;> rcases sy with (_ | (_ | _)) <;>
    rfl

private theorem measurable_exchangeFillingNativeArmPairWeight (s : Option Bool)
    (w : Species s → Species s → ℝ) (hw : Measurable (Function.uncurry w)) :
    Measurable (Function.uncurry (exchangeFillingNativeArmPairWeight s w)) := by
  let : MeasurableSpace (Option Bool) := ⊤
  let : MeasurableSingletonClass (Option Bool) := ⟨fun _ ↦ trivial⟩
  let tag : Point → Option Bool := Sum.elim (Sum.elim (fun _ ↦ some false) (fun _ ↦ some true)) (fun _ ↦ none)
  have hTag : Measurable tag := (measurable_const.sumElim measurable_const).sumElim measurable_const
  let zL : Point → Torus L := Sum.elim (Sum.elim id (fun _ ↦ 0)) (fun _ ↦ 0)
  let zM : Point → Torus M := Sum.elim (Sum.elim (fun _ ↦ 0) id) (fun _ ↦ 0)
  let zD : Point → Torus M := Sum.elim (fun _ ↦ 0) id
  have hzL : Measurable zL := (measurable_id.sumElim measurable_const).sumElim measurable_const
  have hzM : Measurable zM := (measurable_const.sumElim measurable_id).sumElim measurable_const
  have hzD : Measurable zD := measurable_const.sumElim measurable_id
  have hPred (s : Option Bool) : MeasurableSet {z : Point × Point | tag z.1 = s ∧ tag z.2 = s} :=
    (measurable_fst (hTag (measurableSet_singleton s))).inter
      (measurable_snd (hTag (measurableSet_singleton s)))
  have hComp (s : Option Bool) (P : Point → Species s) (hP : Measurable P)
      (f : Species s → Species s → ℝ) (hf : Measurable (Function.uncurry f)) :
      Measurable (fun z : Point × Point ↦ if tag z.1 = s ∧ tag z.2 = s then f (P z.1) (P z.2) else 0) :=
    Measurable.ite (hPred s) (hf.comp ((hP.comp measurable_fst).prodMk (hP.comp measurable_snd))) measurable_const
  rcases s with (_ | (_ | _))
  · convert hComp none zD hzD w hw using 1
    ext ⟨x, y⟩ : 1
    rcases x with (x | x) | x <;> rcases y with (y | y) | y <;> rfl
  · convert hComp (some false) zL hzL w hw using 1
    ext ⟨x, y⟩ : 1
    rcases x with (x | x) | x <;> rcases y with (y | y) | y <;> rfl
  · convert hComp (some true) zM hzM w hw using 1
    ext ⟨x, y⟩ : 1
    rcases x with (x | x) | x <;> rcases y with (y | y) | y <;> rfl

/-- Sum a native pair charge over ordered distinct pairs. -/
def exchangeFillingNativeArmOrderedPairs (s : Option Bool)
    (w : Species s → Species s → ℝ) (x : ι → Point) : ℝ :=
  ∑ i, ∑ j, if i = j then 0 else exchangeFillingNativeArmPairWeight s w (x i) (x j)

/-- The same ordered pair charge on the actual selected occupation marginal. -/
def exchangeFillingOccupationArmOrderedPairs (s : Option Bool)
    (w : Species s → Species s → ℝ)
    (k : ExchangeOccupations (Option Bool) (Fintype.card ι)) (x : ExchangeSectorPositions Species k.val) : ℝ :=
  ∑ i : Fin (k.val s), ∑ j : Fin (k.val s), if i = j then 0 else w (x s i) (x s j)

private theorem exchangeFillingNativeArmOrderedPairs_perm (s : Option Bool)
    (w : Species s → Species s → ℝ) (x : ι → Point) (σ : Equiv.Perm ι) :
    exchangeFillingNativeArmOrderedPairs s w (x ∘ σ) = exchangeFillingNativeArmOrderedPairs s w x := by
  unfold exchangeFillingNativeArmOrderedPairs
  simp only [Function.comp_apply]
  let f (i j : ι) := if i = j then 0 else exchangeFillingNativeArmPairWeight s w (x i) (x j)
  have h (i j : ι) : (if i = j then 0 else exchangeFillingNativeArmPairWeight s w (x (σ i)) (x (σ j))) =
      f (σ i) (σ j) := by simp [f, σ.injective.eq_iff]
  simp_rw [h]
  calc
    _ = ∑ i, ∑ j, f (σ i) j := Finset.sum_congr rfl fun i _ ↦ Equiv.sum_comp σ (f (σ i))
    _ = _ := Equiv.sum_comp σ (fun i ↦ ∑ j, f i j)

private theorem measurable_exchangeFillingNativeArmOrderedPairs (s : Option Bool)
    (w : Species s → Species s → ℝ) (hw : Measurable (Function.uncurry w)) :
    Measurable (exchangeFillingNativeArmOrderedPairs (ι := ι) s w) := by
  apply Finset.measurable_sum _
  intro i _
  apply Finset.measurable_sum _
  intro j _
  by_cases h : i = j
  · simp [h]
  · simp only [h, ite_false]
    have hEval : Measurable (fun x : ι → Point ↦ (x i, x j)) :=
      (measurable_pi_apply i).prodMk (measurable_pi_apply j)
    exact (measurable_exchangeFillingNativeArmPairWeight s w hw).comp hEval

private theorem exchangeFillingNativeArmWeight_bounds (s : Option Bool)
    (w : Species s → Species s → ℝ) {D : ℝ} (hD : 0 ≤ D) (h₀ : ∀ x y, 0 ≤ w x y)
    (h₁ : ∀ x y, w x y ≤ D) (x y : Point) :
    0 ≤ exchangeFillingNativeArmPairWeight s w x y ∧ exchangeFillingNativeArmPairWeight s w x y ≤ D := by
  rcases s with (_ | (_ | _)) <;> rcases x with (x | x) | x <;> rcases y with (y | y) | y <;>
    first | exact ⟨h₀ _ _, h₁ _ _⟩ | exact ⟨le_rfl, hD⟩

set_option maxHeartbeats 1100000 in
private theorem exchangeFillingNativeArmOrderedPairs_join
    (s : Option Bool) (w : Species s → Species s → ℝ)
    (a : ι → Option Bool) (k : ExchangeOccupations (Option Bool) (Fintype.card ι))
    (ha : exchangeOccupation a = k) (x : ExchangeSectorPositions Species k.val) :
    exchangeFillingNativeArmOrderedPairs s w
      (fun i ↦ exchangeFillingNativeOfTagged L M (exchangeAssignmentInjection a (exchangeJoinSector a k ha x) i)) =
      exchangeFillingOccupationArmOrderedPairs s w k x := by
  let e := exchangeFibresFin a k ha
  let J := fun i ↦ exchangeAssignmentInjection a (exchangeJoinSector a k ha x) i
  let F (z : Σ t, Fin (k.val t)) : Σ t, Species t := ⟨z.1, x z.1 z.2⟩
  have hTag (j : Σ t, Fin (k.val t)) : J (e j) = F j := by
    apply Sigma.ext (exchangeFibresFin_species a k ha j)
    change HEq (exchangeJoinSector a k ha x (e j)) (x j.1 j.2)
    rw [exchangeJoinSector_apply_equiv, eqRec_eq_cast]
    exact cast_heq _ _
  let f (y z : Σ t, Fin (k.val t)) := if y = z then 0 else exchangeFillingNativeArmPairWeight s w
    (exchangeFillingNativeOfTagged L M (F y)) (exchangeFillingNativeOfTagged L M (F z))
  change (∑ i : ι, ∑ j : ι, if i = j then 0 else exchangeFillingNativeArmPairWeight s w
    (exchangeFillingNativeOfTagged L M (J i)) (exchangeFillingNativeOfTagged L M (J j))) = _
  calc
    _ = ∑ y, ∑ z, f y z := by
      rw [← Equiv.sum_comp e]
      apply Finset.sum_congr rfl
      intro y _
      rw [← Equiv.sum_comp e]
      apply Finset.sum_congr rfl
      intro z _
      simp only [hTag, e.injective.eq_iff, f]
    _ = ∑ i : Fin (k.val s), ∑ z, f ⟨s, i⟩ z := by
      rw [Fintype.sum_sigma]
      apply Finset.sum_eq_single s
      · intro t _ ht
        apply Finset.sum_eq_zero
        intro i _
        apply Finset.sum_eq_zero
        intro z _
        simp [f, exchangeFillingNativeArmPairWeight_tag, F, ht]
      · exact fun h ↦ (h (Finset.mem_univ s)).elim
    _ = _ := by
      unfold exchangeFillingOccupationArmOrderedPairs
      apply Finset.sum_congr rfl
      intro i _
      rw [Fintype.sum_sigma]
      calc
        _ = ∑ j : Fin (k.val s), f ⟨s, i⟩ ⟨s, j⟩ := by
          apply Finset.sum_eq_single s
          · intro t _ ht
            apply Finset.sum_eq_zero
            intro j _
            simp [f, exchangeFillingNativeArmPairWeight_tag, F, ht]
          · exact fun h ↦ (h (Finset.mem_univ s)).elim
        _ = _ := by
          apply Finset.sum_congr rfl
          intro j _
          simp [f, exchangeFillingNativeArmPairWeight_tag, F]

set_option maxHeartbeats 1500000 in
/-- The true sum of native ordered pair energies of any species is the
sum of the corresponding reblocked occupation-sector expectations. -/
theorem integral_exchangeFillingNativeArmOrderedPairs_eq_reblock
    (s : Option Bool) (w : Species s → Species s → ℝ) (hw : Measurable (Function.uncurry w))
    {D : ℝ} (hD : 0 ≤ D) (h₀ : ∀ x y, 0 ≤ w x y) (h₁ : ∀ x y, w x y ≤ D)
    (V : Lp ℂ 2 OutputVolume) (hSym : ∀ σ : Equiv.Perm ι, ∀ᵐ x ∂OutputVolume, V (x ∘ σ) = V x) :
    let W := exchangeFillingNativeTagging L M V
    let hW := exchangeFillingNativeTagging_preserves_symmetry L M V hSym
    let A := exchangeFillingAssignmentIsometry SpeciesVolume W
    let hA := exchangeFillingAssignmentIsometry_mem_bosonic SpeciesVolume W hW
    let R := exchangeBosonicReblock SpeciesVolume ⟨A, hA⟩
    (∑ k : ExchangeOccupations (Option Bool) (Fintype.card ι),
      ∫ x, exchangeFillingOccupationArmOrderedPairs s w k x * ‖(R k).val x‖ ^ 2
        ∂exchangeSectorMeasure SpeciesVolume k.val) =
      ∫ x, exchangeFillingNativeArmOrderedPairs s w x * ‖V x‖ ^ 2 ∂OutputVolume := by
  intro W hW A hA R
  let F (x : ι → Σ t, Species t) := fun i ↦ exchangeFillingNativeOfTagged L M (x i)
  let c := exchangeFillingNativeArmOrderedPairs (ι := ι) s w ∘ F
  let cA (a : ι → Option Bool) (x : ExchangeAssignmentPositions Species a) := c (exchangeAssignmentInjection a x)
  let cR := exchangeFillingOccupationArmOrderedPairs (ι := ι) s w
  have hm := measurePreserving_exchangeFillingNativeOfTagged_pi (ι := ι) L M
  have hMeas := measurable_exchangeFillingNativeArmOrderedPairs (ι := ι) s w hw
  have hc : Measurable c := hMeas.comp hm.measurable
  have hcA (a : ι → Option Bool) : Measurable (cA a) := hc.comp (measurable_exchangeAssignmentInjection a)
  have hRel (a b : ι → Option Bool) (σ : Equiv.Perm ι) (hσ : b ∘ σ = a)
      (x : ExchangeAssignmentPositions Species b) : cA a (exchangeRelabelPositions a b σ hσ x) = cA b x := by
    have hTag (i : ι) : exchangeAssignmentInjection a (exchangeRelabelPositions a b σ hσ x) i =
        exchangeAssignmentInjection b x (σ i) := by
      apply Sigma.ext (congrFun hσ i).symm
      change HEq (exchangeRelabelPositions a b σ hσ x i) (x (σ i))
      rw [exchangeRelabelPositions, eqRec_eq_cast]
      exact cast_heq _ _
    unfold cA c
    simp only [Function.comp_apply, F, hTag]
    exact exchangeFillingNativeArmOrderedPairs_perm s w (F (exchangeAssignmentInjection b x)) σ
  have hGroup (a : ι → Option Bool) (k : ExchangeOccupations (Option Bool) (Fintype.card ι))
      (ha : exchangeOccupation a = k) (x : ExchangeSectorPositions Species k.val) :
      cA a (exchangeJoinSector a k ha x) = cR k x := exchangeFillingNativeArmOrderedPairs_join s w a k ha x
  have hBound (x : ι → Point) : 0 ≤ exchangeFillingNativeArmOrderedPairs s w x ∧
      exchangeFillingNativeArmOrderedPairs s w x ≤ ∑ _ : ι, ∑ _ : ι, D := by
    constructor
    · exact Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ by
        split
        · exact le_rfl
        · exact (exchangeFillingNativeArmWeight_bounds s w hD h₀ h₁ (x i) (x j)).1
    · exact Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ by
        split
        · exact hD
        · exact (exchangeFillingNativeArmWeight_bounds s w hD h₀ h₁ (x i) (x j)).2
  have hRead := exchangeBosonicReblock_positionTest_expectation SpeciesVolume ⟨A, hA⟩ cA hcA cR hRel hGroup
  have hARead := exchangeFillingAssignmentIsometry_positionTest_expectation SpeciesVolume W c hc
    (fun x ↦ (hBound (F x)).1) (fun x ↦ (hBound (F x)).2)
  refine hRead.trans (hARead.trans ?_)
  have hW := Lp.coeFn_compMeasurePreserving V hm
  change W =ᵐ[_] (fun x ↦ V (F x)) at hW
  calc
    _ = ∫ x, c x * ‖V (F x)‖ ^ 2 ∂(Measure.pi fun _ : ι ↦ exchangeSpeciesSumMeasure SpeciesVolume) := by
      apply integral_congr_ae
      filter_upwards [hW] with x hx
      rw [hx]
    _ = _ := by
      let g (x : ι → Point) := exchangeFillingNativeArmOrderedPairs s w x * ‖V x‖ ^ 2
      have hg : Measurable g := hMeas.mul ((Lp.stronglyMeasurable V).measurable.norm.pow_const 2)
      have hMeasure := congrArg (fun ν : Measure (ι → Point) ↦ ∫ x, g x ∂ν) hm.map_eq
      exact (integral_map hm.measurable.aemeasurable hg.aestronglyMeasurable).symm.trans hMeasure

end
end BoseEinstein
