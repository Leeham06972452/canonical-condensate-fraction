import BoseEinstein.WholePeriodBathMeshClocks
import BoseEinstein.DeletionTransportArmBathFromGeometry

/-! # A physical frozen-bath mesh for a whole-period arm -/

namespace BoseEinstein.MarkedSegment.WholePeriodBath

open Set
open OAI.HardSphere.GaussianPacking
open OAI.HardSphere.PathCutoff
open OAI.HardSphere.Wiener (Time)

noncomputable section

/-- Original half-period labels of the frozen pieces and the oriented
moving arm. A true half tag denotes the second half of an original leg. -/
structure Layout (F ι : Type*) (k : ℕ) where
  permutation : Equiv.Perm ι
  mark : ι
  incoming : Bool
  secondHalf : F → Bool
  label : F → ι
  frozen : F → ℝ → Point

namespace Layout

variable {F ι : Type*} {k : ℕ} (L : Layout F ι k)

def slot (i : Fin (halfPieces k)) : ℕ := wholeArmPieceIndex k (L.incoming, i)

def frozenStart (f : F) : ℕ × ι := (if L.secondHalf f then 0 else 1, L.label f)

def frozenCut (f : F) (b : Bool) : ℕ × ι :=
  if b then nextHalfCut L.permutation (L.frozenStart f) else L.frozenStart f

def movingCut (i : Fin (halfPieces k)) (b : Bool) : ℕ × ι :=
  wholePiecePinAddress L.permutation k L.mark (L.slot i) (forwardPin L.incoming b)

def outerCut (b : Bool) : ℕ × ι :=
  wholeCut L.permutation k L.mark (if b then halfPieces k else if L.incoming then 0 else 2 * halfPieces k)

def matchingHalf (f : F) (i : Fin (halfPieces k)) : Prop :=
  L.slot i % 2 = (L.frozenStart f).1

/-- Same-phase full intervals exclude the original leg from the comparison. -/
def diagonal (f : F) (i : Fin (halfPieces k)) : Prop :=
  L.matchingHalf f i ∧
    wholePiecePinAddress L.permutation k L.mark (L.slot i) false ≠ L.frozenCut f false

/-- Opposite half classes have only endpoint comparisons. Their shared
original cut vertex is excluded when the endpoint addresses agree. -/
def joint (f : F) (i : Fin (halfPieces k)) (b : Bool) : Prop :=
  ¬ L.matchingHalf f i ∧ L.movingCut i b ≠ L.frozenCut f (!forwardPin L.incoming b)

def localOverlap (f : F) (i : Fin (halfPieces k)) (q v : Time) : Prop :=
  (L.diagonal f i ∧ v = forward L.incoming q) ∨
    ∃ b : Bool, L.joint f i b ∧ q = pinTime b ∧ v = pinTime (!forwardPin L.incoming b)

/-- The admissible physical overlap after the half-phase classification. -/
def overlap (f : F) (s v : Time) : Prop :=
  ∃ (i : Fin (halfPieces k)) (q : Time), meshTime i q = s ∧ L.localOverlap f i q v

/-- The corresponding frozen pin at the phase of an outer moving pin. -/
def bathPin (f : F) (b : Bool) : Bool := forwardPin (L.secondHalf f) b

private theorem movingCut_outerCut (i : Fin (halfPieces k)) (b : Bool)
    (hi : if b then i.val + 1 = halfPieces k else i.val = 0) :
    L.movingCut i b = L.outerCut b := by
  have hN := halfPieces_pos k
  cases b <;> cases hInc : L.incoming <;>
    simp only [Bool.false_eq_true, ite_false, ite_true] at hi
  all_goals
    simp only [movingCut, slot, forwardPin, hInc, Bool.false_eq_true, ite_false, ite_true,
      Bool.not_false, Bool.not_true, wholePiecePinAddress, outerCut, wholeArmPieceIndex]
    congr 1
    all_goals omega

private theorem frozenCut_tag (f : F) (c : Bool) :
    (L.frozenCut f c).1 = if c then 1 - (L.frozenStart f).1 else (L.frozenStart f).1 := by
  cases hF : L.secondHalf f <;> cases c <;> simp [frozenCut, frozenStart, nextHalfCut, hF]

private theorem movingCut_tag (i : Fin (halfPieces k)) (c : Bool) :
    (L.movingCut i c).1 = if forwardPin L.incoming c then 1 - L.slot i % 2 else L.slot i % 2 := by
  unfold movingCut wholePiecePinAddress
  cases forwardPin L.incoming c
  · simp [wholeCut]
  · change (L.slot i + 1) % 2 = 1 - L.slot i % 2
    omega

private theorem outerCut_tag (c : Bool) :
    (L.outerCut c).1 = if c then 1 else 0 := by
  cases c <;> cases h : L.incoming <;> simp [outerCut, wholeCut, halfPieces, h]

private theorem frozenCut_bathPin_tag (f : F) (b : Bool) :
    (L.frozenCut f (L.bathPin f b)).1 = if b then 1 else 0 := by
  cases hF : L.secondHalf f <;> cases b <;>
    simp [frozenCut, frozenStart, nextHalfCut, bathPin, forwardPin, hF]

private theorem frozenCut_pin_injective (f : F) :
    Function.Injective (fun c ↦ (L.frozenCut f c).1) := by
  intro c d h
  cases hF : L.secondHalf f <;> cases c <;> cases d <;>
    simp_all [frozenCut, frozenStart, nextHalfCut]

private theorem diagonal_tag_eq {f : F} {i : Fin (halfPieces k)}
    (h : L.diagonal f i) (c : Bool) :
    (L.movingCut i c).1 = (L.frozenCut f (forwardPin L.incoming c)).1 := by
  rw [L.movingCut_tag, L.frozenCut_tag]
  rw [show L.slot i % 2 = (L.frozenStart f).1 from h.1]

private theorem joint_tag_eq {f : F} {i : Fin (halfPieces k)} {c : Bool}
    (h : L.joint f i c) :
    (L.movingCut i c).1 = (L.frozenCut f (!forwardPin L.incoming c)).1 := by
  have hNe : L.slot i % 2 ≠ (L.frozenStart f).1 := h.1
  have hTag : (L.frozenStart f).1 ≤ 1 := by
    cases hF : L.secondHalf f <;> simp [frozenStart, hF]
  rw [L.movingCut_tag, L.frozenCut_tag]
  cases forwardPin L.incoming c <;> simp
  all_goals omega

private theorem nextHalfCut_ne_of_sameTag {σ : Equiv.Perm ι} {p q : ℕ × ι}
    (hTag : p.1 = q.1) (hNe : p ≠ q) : nextHalfCut σ p ≠ nextHalfCut σ q := by
  rintro he
  apply hNe
  rcases p with ⟨tag, i⟩
  rcases q with ⟨tag', j⟩
  change tag = tag' at hTag
  subst tag'
  have h := congrArg Prod.snd he
  by_cases hz : tag = 0
  · simp only [nextHalfCut, hz, ite_true] at h
    exact Prod.ext rfl (σ.injective h)
  · simp only [nextHalfCut, hz, ite_false] at h
    exact Prod.ext rfl h

private theorem diagonal_cut_distinct {f : F} {i : Fin (halfPieces k)}
    (h : L.diagonal f i) (c : Bool) :
    L.movingCut i c ≠ L.frozenCut f (forwardPin L.incoming c) := by
  unfold movingCut frozenCut
  cases forwardPin L.incoming c
  · exact h.2
  · change wholeCut L.permutation k L.mark (L.slot i + 1) ≠
      nextHalfCut L.permutation (L.frozenStart f)
    rw [← nextHalfCut_wholeCut]
    exact nextHalfCut_ne_of_sameTag h.1 h.2

private theorem opposite_pinTime_of_near {b : ℝ} (hHalf : b < 1 / 2) {c d : Bool}
    (h : |(pinTime c : ℝ) - (pinTime d : ℝ)| ≤ b) : c = d := by
  cases c <;> cases d <;> simp [pinTime] at h ⊢
  all_goals linarith

/-- A shared original cut pin never generates an overlap, including
when the two endpoints are represented from opposite half-periods. -/
theorem not_localOverlap_sharedCut (f : F) (i : Fin (halfPieces k)) (c d : Bool)
    (hCut : L.movingCut i c = L.frozenCut f d) :
    ¬ L.localOverlap f i (pinTime c) (pinTime d) := by
  have pin_injective : Function.Injective pinTime := by
    intro a b h
    apply opposite_pinTime_of_near (b := 0) (by norm_num)
    rw [h, sub_self, abs_zero]
  rintro (⟨hD, hPin⟩ | ⟨b, hJ, hC, hD⟩)
  · rw [forward_pinTime] at hPin
    obtain rfl := pin_injective hPin
    exact L.diagonal_cut_distinct hD c hCut
  · obtain rfl := pin_injective hC
    obtain rfl := pin_injective hD
    exact hJ.2 hCut

private theorem frozenBuffer_of_localOverlap {f : F} {i : Fin (halfPieces k)} {q v : Time}
    (h : L.localOverlap f i q v) {b : ℝ} (hb : 0 ≤ b) (hHalf : b < 1 / 2) (c : Bool)
    (hi : if c then i.val + 1 = halfPieces k else i.val = 0)
    (hq : |(q : ℝ) - ((pinTime c : Time) : ℝ)| ≤ b) :
    L.outerCut c ≠ L.frozenCut f (L.bathPin f c) ∧
      |(v : ℝ) - ((pinTime (L.bathPin f c) : Time) : ℝ)| ≤ b := by
  have hOuter := L.movingCut_outerCut i c hi
  have hPin (d : Bool) (hd : (L.movingCut i c).1 = (L.frozenCut f d).1) : d = L.bathPin f c := by
    apply L.frozenCut_pin_injective f
    change (L.frozenCut f d).1 = (L.frozenCut f (L.bathPin f c)).1
    rw [← hd, hOuter, L.outerCut_tag, L.frozenCut_bathPin_tag]
  rcases h with ⟨hD, rfl⟩ | ⟨d, hJ, rfl, rfl⟩
  · have hDpin := hPin _ (L.diagonal_tag_eq hD c)
    have hNe := L.diagonal_cut_distinct hD c
    rw [hOuter, hDpin] at hNe
    refine ⟨hNe, ?_⟩
    rw [← hDpin, ← forward_pinTime, forward_abs_sub]
    exact hq
  · obtain rfl : d = c := opposite_pinTime_of_near hHalf hq
    have hJpin := hPin _ (L.joint_tag_eq hJ)
    have hNe := hJ.2
    rw [hOuter, hJpin] at hNe
    refine ⟨hNe, ?_⟩
    rw [hJpin, sub_self, abs_zero]
    exact hb

/-- There is one interior interval per matching piece and one constant
interval per admissible opposite-phase joint in the sample window. -/
abbrev Interval (b : ℝ) :=
  {p : F × Fin (halfPieces k) // L.diagonal p.1 p.2} ⊕
    {p : F × Fin (halfPieces k) × Bool // L.joint p.1 p.2.1 p.2.2 ∧
      b / (halfPieces k : ℝ) ≤ (meshTime p.2.1 (pinTime p.2.2) : ℝ) ∧
      b / (halfPieces k : ℝ) ≤ 1 - (meshTime p.2.1 (pinTime p.2.2) : ℝ)}

def geometry (β b : ℝ) (hb : 0 ≤ b) (hHalf : b < 1 / 2) : DeletionArmBathGeometry F (L.Interval b) where
  overlap := L.overlap
  pin f c := pinTime (L.bathPin f c)
  duration _ := β / 2
  frozen := L.frozen
  piece
    | .inl p => p.1.1
    | .inr p => p.1.1
  armClock
    | .inl p => fun q ↦ meshTime p.1.2 ((localInterior hb hHalf p.1.2).globalTime q)
    | .inr p => fun _ ↦ meshTime p.1.2.1 (pinTime p.1.2.2)
  frozenClock
    | .inl p => fun q ↦ forward L.incoming ((localInterior hb hHalf p.1.2).globalTime q)
    | .inr p => fun _ ↦ pinTime (!forwardPin L.incoming p.1.2.2)

/-- Every mesh clock records an admissible physical overlap. -/
theorem geometry_synchronized (β b : ℝ) (hb : 0 ≤ b) (hHalf : b < 1 / 2) :
    let G := L.geometry β b hb hHalf
    ∀ j q, G.overlap (G.piece j) (G.armClock j q) (G.frozenClock j q) := by
  intro G j q
  cases j with
  | inl j =>
    exact ⟨j.1.2, (localInterior hb hHalf j.1.2).globalTime q, rfl, Or.inl ⟨j.2, rfl⟩⟩
  | inr j =>
    exact ⟨j.1.2.1, pinTime j.1.2.2, rfl, Or.inr ⟨j.1.2.2, j.2.1, rfl, rfl⟩⟩

/-- The clipped affine clocks satisfy both modulus bounds and stay in
the normalized full-arm interior. -/
theorem geometry_clock_bounds (β b : ℝ) (hb : 0 ≤ b) (hHalf : b < 1 / 2) :
    let G := L.geometry β b hb hHalf
    (∀ j (s q : Time), |(G.armClock j s : ℝ) - (G.armClock j q : ℝ)| ≤ |(s : ℝ) - (q : ℝ)|) ∧
    (∀ j (s q : Time), |(G.frozenClock j s : ℝ) - (G.frozenClock j q : ℝ)| ≤ |(s : ℝ) - (q : ℝ)|) ∧
    ∀ j q, b / (halfPieces k : ℝ) ≤ (G.armClock j q : ℝ) ∧
      b / (halfPieces k : ℝ) ≤ 1 - (G.armClock j q : ℝ) := by
  intro G
  refine ⟨?_, ?_, ?_⟩
  · intro j s q
    cases j with
    | inl j => exact (meshTime_abs_sub_le j.1.2 _ _).trans (interval_abs_sub_le _ s q)
    | inr j =>
      change |(meshTime j.1.2.1 (pinTime j.1.2.2) : ℝ) -
        (meshTime j.1.2.1 (pinTime j.1.2.2) : ℝ)| ≤ _
      rw [sub_self, abs_zero]
      exact abs_nonneg _
  · intro j s q
    cases j with
    | inl j =>
      change |(forward L.incoming _ : ℝ) - (forward L.incoming _ : ℝ)| ≤ _
      exact (forward_abs_sub L.incoming _ _).le.trans (interval_abs_sub_le _ s q)
    | inr j =>
      change |(pinTime (!forwardPin L.incoming j.1.2.2) : ℝ) -
        (pinTime (!forwardPin L.incoming j.1.2.2) : ℝ)| ≤ _
      rw [sub_self, abs_zero]
      exact abs_nonneg _
  · intro j q
    cases j with
    | inl j => exact (wholeClock_interior_iff hb hHalf _ _).mpr ((localInterior hb hHalf _).globalTime_mem_whole q)
    | inr j => exact j.2.2

/-- Every admissible interior overlap is represented by its two
synchronized clocks, including the singleton comparisons at cuts. -/
theorem geometry_covers_interior (β b : ℝ) (hb : 0 ≤ b) (hHalf : b < 1 / 2)
    (f : F) (s v : Time) (h : L.overlap f s v)
    (hs₀ : b / (halfPieces k : ℝ) ≤ (s : ℝ)) (hs₁ : b / (halfPieces k : ℝ) ≤ 1 - (s : ℝ)) :
    let G := L.geometry β b hb hHalf
    ∃ j q, G.piece j = f ∧ G.armClock j q = s ∧ G.frozenClock j q = v := by
  intro G
  rcases h with ⟨i, p, rfl, ⟨hD, rfl⟩ | ⟨c, hJ, rfl, rfl⟩⟩
  · let C := localInterior hb hHalf i
    have hp := (wholeClock_interior_iff hb hHalf i p).mp ⟨hs₀, hs₁⟩
    refine ⟨Sum.inl ⟨(f, i), hD⟩, C.localTime p, rfl, ?_, ?_⟩
    · exact congrArg (meshTime i) (C.globalTime_localTime hp)
    · exact congrArg (forward L.incoming) (C.globalTime_localTime hp)
  · exact ⟨Sum.inr ⟨(f, i, c), hJ, hs₀, hs₁⟩, 0, rfl, rfl, rfl⟩

/-- Each frozen piece contributes at most one interval and two joint
indices per moving elementary piece. -/
theorem interval_card_le [Fintype F] {b : ℝ} [Fintype (L.Interval b)] :
    Fintype.card (L.Interval b) ≤ 3 * Fintype.card F * halfPieces k := by
  let f : L.Interval b → (F × Fin (halfPieces k)) ⊕ (F × Fin (halfPieces k) × Bool) :=
    Sum.map Subtype.val Subtype.val
  have hf : Function.Injective f := Sum.map_injective.mpr ⟨Subtype.val_injective, Subtype.val_injective⟩
  have hc := Fintype.card_le_of_injective f hf
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool] at hc
  exact hc.trans_eq (by ring)

/-- Conversion from the elementary half-period buffer to the full
normalized bridge clock. -/
theorem normalized_buffer {β b u : ℝ} (hβ : 0 < β) (hScale : (β / 2) * b = u ^ (1 / 4 : ℝ)) :
    b / (halfPieces k : ℝ) = u ^ (1 / 4 : ℝ) / ((halfPieces k : ℝ) * (β / 2)) := by
  have hN := halfPieces_cast_pos k
  rw [← hScale]
  field_simp

/-- For the whole-period arm, the original cut-address separation test
supplies the two full-pin buffer alternatives. All remaining comparisons
are on the constructed synchronized mesh intervals. -/
theorem geometry_covers {β b u gap : ℝ} (hβ : 0 < β) (hb : 0 ≤ b) (hHalf : b < 1 / 2)
    (hScale : (β / 2) * b = u ^ (1 / 4 : ℝ)) (anchor mark : Point) :
    let G := L.geometry β b hb hHalf
    (∀ f c, L.outerCut c ≠ L.frozenCut f (L.bathPin f c) →
      gap ≤ dist (if c then mark else anchor) (G.lift f (G.pin f c))) →
    G.Covers ((halfPieces k : ℝ) * (β / 2)) u gap anchor mark := by
  intro G hSeparation f s v hOverlap
  rcases hOverlap with ⟨i, q, rfl, hLocal⟩
  have hRatio := normalized_buffer (k := k) hβ hScale
  have hδ : 0 ≤ β / 2 := by positivity
  have hB : b < 1 := by linarith only [hHalf]
  have physical_gap (c : Bool)
      (hi : if c then i.val + 1 = halfPieces k else i.val = 0)
      (hq : |(q : ℝ) - (pinTime c : ℝ)| ≤ b) :
      |G.elapsed f v - G.elapsed f (G.pin f c)| ≤ u ^ (1 / 4 : ℝ) ∧
        gap ≤ dist (if c then mark else anchor) (G.lift f (G.pin f c)) := by
    obtain ⟨hDistinct, hV⟩ := L.frozenBuffer_of_localOverlap hLocal hb hHalf c hi hq
    refine ⟨?_, hSeparation f c hDistinct⟩
    change |(β / 2) * (v : ℝ) - (β / 2) * (pinTime (L.bathPin f c) : ℝ)| ≤ _
    rw [← mul_sub, abs_mul, abs_of_nonneg hδ, ← hScale]
    exact mul_le_mul_of_nonneg_left hV hδ
  by_cases hLeft : (meshTime i q : ℝ) ≤ b / (halfPieces k : ℝ)
  · obtain ⟨hi, hq⟩ := (wholeClock_buffer_slots hB i q).1 hLeft
    have hDist : |(q : ℝ) - (pinTime false : ℝ)| ≤ b := by
      change |(q : ℝ) - 0| ≤ b
      rw [sub_zero, abs_of_nonneg q.property.1]
      exact hq
    have h := physical_gap false hi hDist
    exact Or.inl ⟨hLeft.trans_eq hRatio, h.1, h.2⟩
  by_cases hRight : 1 - b / (halfPieces k : ℝ) ≤ (meshTime i q : ℝ)
  · obtain ⟨hi, hq⟩ := (wholeClock_buffer_slots hB i q).2 hRight
    have hDist : |(q : ℝ) - (pinTime true : ℝ)| ≤ b := by
      change |(q : ℝ) - 1| ≤ b
      rw [abs_of_nonpos (sub_nonpos.mpr q.property.2)]
      linarith only [hq]
    have h := physical_gap true hi hDist
    refine Or.inr (Or.inl ⟨?_, h.1, h.2⟩)
    rwa [← hRatio]
  exact Or.inr (Or.inr (L.geometry_covers_interior β b hb hHalf f _ v ⟨i, q, rfl, hLocal⟩
    (le_of_not_ge hLeft) (by linarith only [lt_of_not_ge hRight])))

/-- The physical torus gap at distinct outer cut addresses supplies the
lifted pin gap with the factor used by the coordinate contact samples. -/
theorem geometry_covers_of_torus_separation (side : SideLength) {β b u gap : ℝ}
    (hβ : 0 < β) (hb : 0 ≤ b) (hHalf : b < 1 / 2)
    (hScale : (β / 2) * b = u ^ (1 / 4 : ℝ)) (anchor mark : Point) :
    let G := L.geometry β b hb hHalf
    let proj (p : Point) : Torus side := fun j ↦ (p j : AddCircle side.val)
    (∀ f c, L.outerCut c ≠ L.frozenCut f (L.bathPin f c) →
      gap ≤ torusDistance side (proj (if c then mark else anchor)) (proj (G.lift f (G.pin f c)))) →
    G.Covers ((halfPieces k : ℝ) * (β / 2)) u (gap / 2) anchor mark := by
  intro G proj hGap
  apply L.geometry_covers hβ hb hHalf hScale anchor mark
  intro f c hDistinct
  exact DeletionArmBathGeometry.pinGap_le_dist_of_torus side _ _ (hGap f c hDistinct)

end Layout
end
end BoseEinstein.MarkedSegment.WholePeriodBath
