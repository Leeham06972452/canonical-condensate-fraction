import BoseEinstein.WholePeriodBathGeometry

/-! # Canonical elapsed-time comparisons in the whole-period bath -/

namespace BoseEinstein.MarkedSegment.WholePeriodBath.Layout

open Set MeasureTheory Filter
open OAI.HardSphere.PathCutoff
open OAI.HardSphere.Wiener (Time reverseTime)
open scoped ENNReal

noncomputable section

variable {F ι : Type*} {k : ℕ} (L : Layout F ι k)

/-- The whole moving arm uses physical time relative to the mark. -/
def movingPhase (β : ℝ) (s : Time) : ℝ :=
  let T := (halfPieces k : ℝ) * (β / 2)
  if L.incoming then -T + T * (s : ℝ) else T - T * (s : ℝ)

/-- The frozen piece uses its original forward phase on a permutation leg. -/
def frozenPhase (β : ℝ) (f : F) (v : Time) : ℝ :=
  (if L.secondHalf f then β / 2 else 0) + (v : ℝ) * (β / 2)

/-- Each frozen clock pin has the position of its original cut address.
At the period seam this is the next leg's phase-zero vertex. -/
theorem frozenPhase_pin_path_eq_cutPosition {X : Type*} (γ : ι → ℝ → X) (β : ℝ)
    (hJoin : ∀ i, γ i β = γ (L.permutation i) 0) (f : F) (c : Bool) :
    γ (L.label f) (L.frozenPhase β f (pinTime c)) = wholeCutPosition γ β (L.frozenCut f c) := by
  cases hF : L.secondHalf f <;> cases c <;>
    simp [frozenPhase, pinTime, frozenCut, frozenStart, nextHalfCut, wholeCutPosition, hF, hJoin,
      show β / 2 + β / 2 = β by ring]

theorem movingPhase_piece {β : ℝ} (hβ : 0 < β) (i : Fin (halfPieces k)) (q : Time) :
    L.movingPhase β (meshTime i q) =
      wholeCutTime β k (L.slot i) + (forward L.incoming q : ℝ) * (β / 2) := by
  rw [meshTime_eq_wholeArmPinnedPieceTime hβ k i q]
  have h := wholeArmPinnedPieceTime_eq_slotClock hβ k L.incoming i q
  have hClock : (forward L.incoming q : ℝ) = if L.incoming then (q : ℝ) else 1 - (q : ℝ) := by
    cases hInc : L.incoming <;> rfl
  rw [hClock]
  exact h

private theorem frozenPhase_equalPhase_slot (β : ℝ) (f : F) (v : Time) :
    EqualPhase β (wholeCutTime β k (L.frozenStart f).1 + (v : ℝ) * (β / 2)) (L.frozenPhase β f v) := by
  obtain ⟨n, hn⟩ := wholeCutTime_equalPhase β k (L.frozenStart f).1
  refine ⟨n, ?_⟩
  cases hF : L.secondHalf f <;> simp [frozenPhase, frozenStart, hF] at hn ⊢
  all_goals linarith only [hn]

private theorem equalPhase_replace_right {β x y z : ℝ} (h : EqualPhase β y z) :
    EqualPhase β x y ↔ EqualPhase β x z := by
  obtain ⟨m, hm⟩ := h
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨n + m, ?_⟩
    push_cast
    linarith only [hn, hm]
  · rintro ⟨n, hn⟩
    refine ⟨n - m, ?_⟩
    push_cast
    linarith only [hn, hm]

private theorem pinTime_injective : Function.Injective pinTime := by
  intro c d h
  cases c <;> cases d
  · rfl
  · have he := congrArg (fun q : Time ↦ (q : ℝ)) h
    norm_num [pinTime] at he
  · have he := congrArg (fun q : Time ↦ (q : ℝ)) h
    norm_num [pinTime] at he
  · rfl

private theorem half_coord_mem {β : ℝ} (hβ : 0 < β) (q : Time) : (q : ℝ) * (β / 2) ∈ Icc 0 (β / 2) :=
  ⟨mul_nonneg q.property.1 (by positivity), mul_le_of_le_one_left (by positivity) q.property.2⟩

private theorem half_coord_injective {β : ℝ} (hβ : 0 < β) :
    Function.Injective (fun q : Time ↦ (q : ℝ) * (β / 2)) :=
  fun _ _ e ↦ Subtype.ext (mul_right_cancel₀ (by positivity : 0 < β / 2).ne' e)

private theorem half_coord_pin (β : ℝ) (c : Bool) :
    (pinTime c : ℝ) * (β / 2) = if c then β / 2 else 0 := by
  cases c <;> simp [pinTime]

private theorem forwardPin_involutive (a c : Bool) : forwardPin a (forwardPin a c) = c := by
  cases a <;> cases c <;> rfl

/-- Exact normalized comparison of the two physical clocks before
filtering comparisons of one original particle-time occurrence. -/
theorem physical_phaseMatch {β : ℝ} (hβ : 0 < β) (f : F) (i : Fin (halfPieces k)) (q v : Time) :
    EqualPhase β (L.movingPhase β (meshTime i q)) (L.frozenPhase β f v) ↔
      (L.matchingHalf f i ∧ v = forward L.incoming q) ∨
        (¬ L.matchingHalf f i ∧ ∃ c, q = pinTime c ∧ v = pinTime (!forwardPin L.incoming c)) := by
  let n := L.slot i
  let m := (L.frozenStart f).1
  have hm : m % 2 = m := by
    dsimp only [m, frozenStart]
    split <;> decide +revert
  rw [← equalPhase_replace_right (L.frozenPhase_equalPhase_slot β f v), L.movingPhase_piece hβ,
    wholePiece_equalPhase_iff hβ k n m (half_coord_mem hβ _) (half_coord_mem hβ _), hm]
  have hEq (c : Bool) :
      (forward L.incoming q : ℝ) * (β / 2) = (if c then β / 2 else 0) →
        q = pinTime (forwardPin L.incoming c) := by
    intro he
    have h := half_coord_injective hβ (he.trans (half_coord_pin β c).symm)
    apply forward_injective L.incoming
    rw [forward_pinTime, forwardPin_involutive]
    exact h
  constructor
  · rintro (⟨hPhase, he⟩ | ⟨hPhase, ⟨hS, hV⟩ | ⟨hS, hV⟩⟩)
    · exact Or.inl ⟨hPhase, (half_coord_injective hβ he).symm⟩
    · have hQ := hEq false hS
      have hV' := half_coord_injective hβ (hV.trans (half_coord_pin β true).symm)
      exact Or.inr ⟨hPhase, forwardPin L.incoming false, hQ,
        by simpa only [forwardPin_involutive, Bool.not_false] using hV'⟩
    · have hQ := hEq true hS
      have hV' := half_coord_injective hβ (hV.trans (half_coord_pin β false).symm)
      exact Or.inr ⟨hPhase, forwardPin L.incoming true, hQ,
        by simpa only [forwardPin_involutive, Bool.not_true] using hV'⟩
  · rintro (⟨hPhase, rfl⟩ | ⟨hPhase, c, rfl, rfl⟩)
    · exact Or.inl ⟨hPhase, rfl⟩
    · refine Or.inr ⟨hPhase, ?_⟩
      rw [forward_pinTime, half_coord_pin, half_coord_pin]
      cases forwardPin L.incoming c <;> simp

/-- At matching half phases the original leg must differ. At an
opposite-phase joint the two original cut addresses must differ. -/
def distinctOccurrence (f : F) (i : Fin (halfPieces k)) (q v : Time) : Prop :=
  (L.matchingHalf f i →
    wholePiecePinAddress L.permutation k L.mark (L.slot i) false ≠ L.frozenCut f false) ∧
  (¬ L.matchingHalf f i → ∀ c, q = pinTime c → v = pinTime (!forwardPin L.incoming c) →
    L.movingCut i c ≠ L.frozenCut f (!forwardPin L.incoming c))

theorem localOverlap_iff_physical {β : ℝ} (hβ : 0 < β) (f : F) (i : Fin (halfPieces k)) (q v : Time) :
    L.localOverlap f i q v ↔
      EqualPhase β (L.movingPhase β (meshTime i q)) (L.frozenPhase β f v) ∧ L.distinctOccurrence f i q v := by
  rw [L.physical_phaseMatch hβ]
  constructor
  · rintro (⟨hD, rfl⟩ | ⟨c, hJ, rfl, rfl⟩)
    · exact ⟨Or.inl ⟨hD.1, rfl⟩, fun _ ↦ hD.2, fun h ↦ (h hD.1).elim⟩
    · refine ⟨Or.inr ⟨hJ.1, c, rfl, rfl⟩, fun h ↦ (hJ.1 h).elim, fun _ d hd _ ↦ ?_⟩
      obtain rfl : c = d := pinTime_injective hd
      exact hJ.2
  · rintro ⟨⟨hPhase, rfl⟩ | ⟨hPhase, c, hc, hv⟩, hDistinct⟩
    · exact Or.inl ⟨⟨hPhase, hDistinct.1 hPhase⟩, rfl⟩
    · exact Or.inr ⟨c, ⟨hPhase, hDistinct.2 hPhase c hc hv⟩, hc, hv⟩

/-- The mesh uses all and only the physical equal-phase comparisons of
distinct original positions. -/
theorem overlap_iff_physical {β : ℝ} (hβ : 0 < β) (f : F) (s v : Time) :
    L.overlap f s v ↔ EqualPhase β (L.movingPhase β s) (L.frozenPhase β f v) ∧
      ∃ (i : Fin (halfPieces k)) (q : Time), meshTime i q = s ∧ L.distinctOccurrence f i q v := by
  constructor
  · rintro ⟨i, q, rfl, h⟩
    have hp := (L.localOverlap_iff_physical hβ f i q v).mp h
    exact ⟨hp.1, i, q, rfl, hp.2⟩
  · rintro ⟨hp, i, q, rfl, h⟩
    exact ⟨i, q, rfl, (L.localOverlap_iff_physical hβ f i q v).mpr ⟨hp, h⟩⟩

def pairClock (i : Fin (halfPieces k)) (q : Time) : Time × Time :=
  (meshTime i q, forward L.incoming q)

theorem continuous_pairClock (i : Fin (halfPieces k)) : Continuous (L.pairClock i) := by
  have hf : Continuous (forward L.incoming) := by
    cases h : L.incoming
    · exact reverseTime.continuous
    · exact continuous_id
  exact (meshTime_continuous i).prodMk hf

private def diagonalSlice (f : F) (i : Fin (halfPieces k)) : Set (Time × Time) :=
  {τ | L.diagonal f i ∧ τ ∈ range (L.pairClock i)}

private def jointSlice (f : F) (i : Fin (halfPieces k)) (c : Bool) : Set (Time × Time) :=
  {τ | L.joint f i c ∧ τ = (meshTime i (pinTime c), pinTime (!forwardPin L.incoming c))}

/-- The physical hard-contact comparisons are a closed union of clock
diagonals and isolated genuine joints. -/
theorem isClosed_overlap (f : F) : IsClosed {τ : Time × Time | L.overlap f τ.1 τ.2} := by
  classical
  have hSet : {τ : Time × Time | L.overlap f τ.1 τ.2} =
      ⋃ i, L.diagonalSlice f i ∪ ⋃ c, L.jointSlice f i c := by
    ext τ
    rcases τ with ⟨s, v⟩
    simp only [mem_ofPred_eq, mem_iUnion, mem_union, diagonalSlice, jointSlice, mem_range, pairClock, Prod.mk.injEq]
    constructor
    · rintro ⟨i, q, hs, ⟨hD, hv⟩ | ⟨c, hJ, rfl, hv⟩⟩
      · exact ⟨i, Or.inl ⟨hD, q, hs, hv.symm⟩⟩
      · exact ⟨i, Or.inr ⟨c, hJ, hs.symm, hv⟩⟩
    · rintro ⟨i, ⟨hD, q, hs, hv⟩ | ⟨c, hJ, hs, hv⟩⟩
      · exact ⟨i, q, hs, Or.inl ⟨hD, hv.symm⟩⟩
      · exact ⟨i, pinTime c, hs.symm, Or.inr ⟨c, hJ, rfl, hv⟩⟩
  rw [hSet]
  apply isClosed_iUnion_of_finite
  intro i
  apply IsClosed.union
  · by_cases h : L.diagonal f i
    · simpa only [diagonalSlice, h, true_and, ofPred_mem_eq] using
        (isCompact_range (L.continuous_pairClock i)).isClosed
    · simpa only [diagonalSlice, h, false_and, ofPred_false] using (isClosed_empty : IsClosed (∅ : Set (Time × Time)))
  · apply isClosed_iUnion_of_finite
    intro c
    by_cases h : L.joint f i c
    · simpa only [jointSlice, h, true_and, id_eq] using
        (isClosed_eq continuous_id (continuous_const
          (y := (meshTime i (pinTime c), pinTime (!forwardPin L.incoming c)))))
    · simpa only [jointSlice, h, false_and, ofPred_false] using (isClosed_empty : IsClosed (∅ : Set (Time × Time)))

/-- Physical elapsed time on a matching half-phase interval, transported
to the moving and frozen normalized clocks. A joint has zero elapsed time. -/
def piecePhaseLaw (β : ℝ) (f : F) (i : Fin (halfPieces k)) : Measure (Time × Time) := by
  classical
  exact if L.diagonal f i then ENNReal.ofReal (β / 2) • (volume : Measure Time).map (L.pairClock i) else 0

instance (β : ℝ) (f : F) (i : Fin (halfPieces k)) : IsFiniteMeasure (L.piecePhaseLaw β f i) := by
  classical
  unfold piecePhaseLaw
  split_ifs
  · constructor
    rw [Measure.smul_apply, smul_eq_mul]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)
  · infer_instance

def phaseLaw (β : ℝ) (f : F) : Measure (Time × Time) := Measure.sum (L.piecePhaseLaw β f)

instance (β : ℝ) (f : F) : SFinite (L.phaseLaw β f) := by
  unfold phaseLaw
  infer_instance

theorem phaseLaw_ae_overlap (β : ℝ) (f : F) :
    ∀ᵐ τ ∂L.phaseLaw β f, L.overlap f τ.1 τ.2 := by
  classical
  apply (Measure.ae_sum_iff).mpr
  intro i
  unfold piecePhaseLaw
  split_ifs with h
  · apply Measure.ae_smul_measure
    refine (ae_map_iff (L.continuous_pairClock i).measurable.aemeasurable
      (L.isClosed_overlap f).measurableSet).mpr ?_
    exact Eventually.of_forall (fun q ↦ ⟨i, q, rfl, Or.inl ⟨h, rfl⟩⟩)
  · simp

open scoped Classical in
/-- Integrating the clock measure is integration in elapsed half-period
time over every admissible elementary interval. -/
theorem lintegral_phaseLaw (β : ℝ) (f : F) {g : Time × Time → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ τ, g τ ∂L.phaseLaw β f =
      ∑ i : Fin (halfPieces k),
        if L.diagonal f i then ENNReal.ofReal (β / 2) * ∫⁻ q, g (L.pairClock i q) else 0 := by
  classical
  rw [phaseLaw, lintegral_sum_measure, tsum_fintype]
  apply Finset.sum_congr rfl
  intro i _
  unfold piecePhaseLaw
  split_ifs
  · rw [lintegral_smul_measure, smul_eq_mul, lintegral_map hg (L.continuous_pairClock i).measurable]
  · simp

/-- The canonical hard slices retain their actual period-shift index. -/
def comparisonTimes (β : ℝ) (f : F) : OpenArmComparisonTimes where
  overlap n := {p | L.overlap f p.1 p.2 ∧ L.movingPhase β p.1 - L.frozenPhase β f p.2 = (n : ℝ) * β}
  closed_overlap n := by
    have hMove : Continuous (L.movingPhase β) := by
      unfold movingPhase
      split_ifs <;> fun_prop
    have hFrozen : Continuous (L.frozenPhase β f) := by unfold frozenPhase; fun_prop
    exact (L.isClosed_overlap f).inter
      (isClosed_eq ((hMove.comp continuous_fst).sub (hFrozen.comp continuous_snd)) continuous_const)
  phase := L.phaseLaw β f
  sfinite_phase := inferInstance

theorem exists_mem_comparisonTimes_overlap_iff {β : ℝ} (hβ : 0 < β) (f : F) (τ : Time × Time) :
    (∃ n, τ ∈ (L.comparisonTimes β f).overlap n) ↔ L.overlap f τ.1 τ.2 := by
  constructor
  · rintro ⟨_, h⟩
    exact h.1
  · intro h
    obtain ⟨n, hn⟩ := ((L.overlap_iff_physical hβ f τ.1 τ.2).mp h).1
    exact ⟨n, h, hn⟩

theorem comparisonTimes_ae_overlap {β : ℝ} (hβ : 0 < β) (f : F) :
    ∀ᵐ τ ∂(L.comparisonTimes β f).phase, ∃ n, τ ∈ (L.comparisonTimes β f).overlap n :=
  (L.phaseLaw_ae_overlap β f).mono fun τ h ↦ (L.exists_mem_comparisonTimes_overlap_iff hβ f τ).mpr h

/-- The physical soft phase measure supplies the phase-law requirement
of the whole-period frozen-bath estimate. -/
theorem geometry_phase_support (β b : ℝ) (hb : 0 ≤ b) (hHalf : b < 1 / 2) :
    ∀ f, ∀ᵐ τ ∂L.phaseLaw β f, (L.geometry β b hb hHalf).overlap f τ.1 τ.2 :=
  L.phaseLaw_ae_overlap β

end
end BoseEinstein.MarkedSegment.WholePeriodBath.Layout
