import BoseEinstein.SubperiodTorusCut
import BoseEinstein.MarkedSegmentWholePeriodCut

/-! # Iterated pinned path disintegration for a whole arm -/

namespace BoseEinstein

open MeasureTheory
open OAI.HardSphere OAI.HardSphere.Wiener
open scoped ENNReal

noncomputable section

/-- An arm with finitely many pieces always has a last positive length. -/
def openArmChainDuration (last : {t : ℝ // 0 < t}) :
    List {t : ℝ // 0 < t} → {t : ℝ // 0 < t}
  | [] => last
  | first :: tail =>
    ⟨first.val + (openArmChainDuration last tail).val,
      add_pos first.property (openArmChainDuration last tail).property⟩

/-- The joint positions and the successive pinned paths, retaining
the last path even when there are no internal joints. -/
def OpenArmChainSample (b : Box) : ℕ → Type
  | 0 => ConfigurationPath b.particles b.side
  | n + 1 => Configuration b × (ConfigurationPath b.particles b.side × OpenArmChainSample b n)

instance openArmChainSampleMeasurable (b : Box) : ∀ n, MeasurableSpace (OpenArmChainSample b n)
  | 0 => inferInstanceAs (MeasurableSpace (ConfigurationPath b.particles b.side))
  | n + 1 =>
    letI := openArmChainSampleMeasurable b n
    inferInstanceAs
      (MeasurableSpace (Configuration b × (ConfigurationPath b.particles b.side × OpenArmChainSample b n)))

/-- Cut a full trajectory at all internal joints. Each successive
piece is normalized to the canonical path time on the unit interval. -/
def openArmChainCut (b : Box) (last : {t : ℝ // 0 < t}) :
    (lengths : List {t : ℝ // 0 < t}) → ConfigurationPath b.particles b.side →
      OpenArmChainSample b lengths.length
  | [], ω => ω
  | first :: tail, ω =>
    let r := openArmChainDuration last tail
    let p := subperiodCutPaths b (subperiodCutTime first.val r.val first.property r.property) ω
    (p.1, (p.2.1, openArmChainCut b last tail p.2.2))

theorem measurable_openArmChainCut (b : Box) (last : {t : ℝ // 0 < t})
    (lengths : List {t : ℝ // 0 < t}) : Measurable (openArmChainCut b last lengths) := by
  induction lengths with
  | nil => exact measurable_id
  | cons first tail ih =>
      let r := openArmChainDuration last tail
      let u := subperiodCutTime first.val r.val first.property r.property
      have h := measurable_subperiodCutPaths b u
      exact h.fst.prodMk (h.snd.fst.prodMk (ih.comp h.snd.snd))

/-- Integrate a chain of actual pinned pieces. Each internal joint is
integrated over torus volume, and each piece carries the free endpoint
heat factor for its own duration and endpoint pair. -/
def lintegral_openArmPinnedChain (b : Box) (last : {t : ℝ // 0 < t}) :
    (lengths : List {t : ℝ // 0 < t}) → LabelledEndpoints b →
      (OpenArmChainSample b lengths.length → ℝ≥0∞) → ℝ≥0∞
  | [], e, f => bridgeEndpointKernel b last.val (fun _ ↦ 1) e *
      ∫⁻ ω, f ω ∂freePinnedPathLaw b last.val e
  | first :: tail, e, f => ∫⁻ y : Configuration b,
      bridgeEndpointKernel b first.val (fun _ ↦ 1) (e.1, y) *
        ∫⁻ ω, lintegral_openArmPinnedChain b last tail (y, e.2) (fun p ↦ f (y, (ω, p)))
          ∂freePinnedPathLaw b first.val (e.1, y)

/-- The single physical pinned law times its free heat density has
exactly the iterated joint-and-path law after taking all cuts. -/
theorem lintegral_openArmChainCut (b : Box) (last : {t : ℝ // 0 < t})
    (lengths : List {t : ℝ // 0 < t}) (e : LabelledEndpoints b)
    {f : OpenArmChainSample b lengths.length → ℝ≥0∞} (hf : Measurable f) :
    let t := (openArmChainDuration last lengths).val
    bridgeEndpointKernel b t (fun _ ↦ 1) e *
      (∫⁻ ω, f (openArmChainCut b last lengths ω) ∂freePinnedPathLaw b t e) =
        lintegral_openArmPinnedChain b last lengths e f := by
  induction lengths generalizing e with
  | nil => rfl
  | cons first tail ih =>
      let r := openArmChainDuration last tail
      let u := subperiodCutTime first.val r.val first.property r.property
      let F (p : SubperiodCutPaths b) := f (p.1, (p.2.1, openArmChainCut b last tail p.2.2))
      have hC := measurable_openArmChainCut b last tail
      have hF : Measurable F :=
        hf.comp (measurable_fst.prodMk (measurable_snd.fst.prodMk (hC.comp measurable_snd.snd)))
      change bridgeEndpointKernel b (first.val + r.val) (fun _ ↦ 1) e *
        (∫⁻ ω, F (subperiodCutPaths b u ω) ∂freePinnedPathLaw b (first.val + r.val) e) = _
      rw [freePinnedPathLaw_subperiodCut b first.property r.property e hF]
      unfold lintegral_openArmPinnedChain
      apply lintegral_congr
      intro y
      let μ := freePinnedPathLaw b first.val (e.1, y)
      let ν := freePinnedPathLaw b r.val (y, e.2)
      let k := bridgeEndpointKernel b r.val (fun _ ↦ 1) (y, e.2)
      have : IsProbabilityMeasure ν := isProbabilityMeasure_freePinnedPathLaw b r.property (y, e.2)
      let G (p : ConfigurationPath b.particles b.side × ConfigurationPath b.particles b.side) :=
        F (y, p)
      have hG : Measurable G := hF.comp measurable_prodMk_left
      change
        (bridgeEndpointKernel b first.val (fun _ ↦ 1) (e.1, y) * k) *
            (∫⁻ p, G p ∂μ.prod ν) =
          bridgeEndpointKernel b first.val (fun _ ↦ 1) (e.1, y) *
            ∫⁻ ω, lintegral_openArmPinnedChain b last tail (y, e.2) (fun p ↦ f (y, (ω, p))) ∂μ
      rw [lintegral_prod G hG.aemeasurable, mul_assoc, ← lintegral_const_mul _ hG.lintegral_prod_right']
      congr 1
      apply lintegral_congr
      intro ω
      exact ih (y, e.2)
        (hf.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id)))

/-- Read one piece of the nested record, in chronological order. -/
def openArmChainPiece (b : Box) : (n : ℕ) → OpenArmChainSample b n → Fin (n + 1) →
    ConfigurationPath b.particles b.side
  | 0, p, _ => p
  | n + 1, p, i => Fin.cases p.2.1 (fun j ↦ openArmChainPiece b n p.2.2 j) i

/-- The normalized parameter of the full arm corresponding to one
piece's normalized parameter. -/
def openArmChainPieceTime (last : {t : ℝ // 0 < t}) :
    (lengths : List {t : ℝ // 0 < t}) → Fin (lengths.length + 1) → Time → Time
  | [], _, s => s
  | first :: tail, i, s =>
    let r := openArmChainDuration last tail
    let u := subperiodCutTime first.val r.val first.property r.property
    Fin.cases (prefixTime u s) (fun j ↦ suffixTime u (openArmChainPieceTime last tail j s)) i

theorem openArmChainPiece_apply_cut (b : Box) (last : {t : ℝ // 0 < t})
    (lengths : List {t : ℝ // 0 < t}) (ω : ConfigurationPath b.particles b.side)
    (i : Fin (lengths.length + 1)) (s : Time) :
    openArmChainPiece b lengths.length (openArmChainCut b last lengths ω) i s =
      ω (openArmChainPieceTime last lengths i s) := by
  induction lengths generalizing ω with
  | nil => rfl
  | cons first tail ih =>
      refine Fin.cases ?_ (fun j ↦ ?_) i
      · rfl
      · let r := openArmChainDuration last tail
        let u := subperiodCutTime first.val r.val first.property r.property
        change openArmChainPiece b tail.length (openArmChainCut b last tail (ω.comp (suffixTime u))) j s =
          (ω.comp (suffixTime u)) (openArmChainPieceTime last tail j s)
        exact ih _ j

/-- Real elapsed time is the sum of preceding durations plus the
elapsed fraction of the specified piece. -/
def openArmChainPieceElapsed (last : {t : ℝ // 0 < t}) :
    (lengths : List {t : ℝ // 0 < t}) → Fin (lengths.length + 1) → Time → ℝ
  | [], _, s => last.val * (s : ℝ)
  | first :: tail, i, s =>
    Fin.cases (first.val * (s : ℝ)) (fun j ↦ first.val + openArmChainPieceElapsed last tail j s) i

theorem openArmChainPieceTime_physical (last : {t : ℝ // 0 < t})
    (lengths : List {t : ℝ // 0 < t}) (i : Fin (lengths.length + 1)) (s : Time) :
    (openArmChainDuration last lengths).val * (openArmChainPieceTime last lengths i s : ℝ) =
      openArmChainPieceElapsed last lengths i s := by
  induction lengths with
  | nil => rfl
  | cons first tail ih =>
      let r := openArmChainDuration last tail
      refine Fin.cases ?_ (fun j ↦ ?_) i
      · exact (subperiodCutTime_physical first.property r.property s).1
      · let u := subperiodCutTime first.val r.val first.property r.property
        let q := openArmChainPieceTime last tail j s
        change (first.val + r.val) * (suffixTime u q : ℝ) =
          first.val + openArmChainPieceElapsed last tail j s
        rw [(subperiodCutTime_physical first.property r.property q).2]
        exact congrArg (fun x ↦ first.val + x) (ih j)

theorem openArmChainDuration_replicate (d : {t : ℝ // 0 < t}) (n : ℕ) :
    (openArmChainDuration d (List.replicate n d)).val = ((n : ℝ) + 1) * d.val := by
  induction n with
  | zero => simp [openArmChainDuration]
  | succ n ih =>
      simp only [List.replicate_succ, openArmChainDuration, ih, Nat.cast_succ]
      ring

theorem openArmChainPieceElapsed_replicate (d : {t : ℝ // 0 < t}) (n : ℕ)
    (i : Fin ((List.replicate n d).length + 1)) (s : Time) :
    openArmChainPieceElapsed d (List.replicate n d) i s = ((i.val : ℝ) + (s : ℝ)) * d.val := by
  induction n with
  | zero => simp [openArmChainPieceElapsed, mul_comm]
  | succ n ih =>
      simp only [List.replicate_succ, List.length_cons] at i ⊢
      refine Fin.cases ?_ (fun j ↦ ?_) i
      · simp [openArmChainPieceElapsed, mul_comm]
      · change d.val + openArmChainPieceElapsed d (List.replicate n d) j s =
          (((j.val + 1 : ℕ) : ℝ) + (s : ℝ)) * d.val
        rw [ih j, Nat.cast_succ]
        ring

namespace MarkedSegment

/-- An eligible whole-period arm has `halfPieces k` elementary
half-period pieces, with the last duration recorded separately. -/
def wholeArmPinnedLengths {β : ℝ} (hβ : 0 < β) (k : ℕ) :
    List {t : ℝ // 0 < t} :=
  List.replicate (2 * k) ⟨β / 2, by positivity⟩

theorem wholeArmPinnedLengths_length {β : ℝ} (hβ : 0 < β) (k : ℕ) :
    (wholeArmPinnedLengths hβ k).length + 1 = halfPieces k := by
  simp [wholeArmPinnedLengths, halfPieces]

theorem wholeArmPinnedLengths_duration {β : ℝ} (hβ : 0 < β) (k : ℕ) :
    (openArmChainDuration ⟨β / 2, by positivity⟩ (wholeArmPinnedLengths hβ k)).val =
      (halfPieces k : ℝ) * (β / 2) := by
  rw [wholeArmPinnedLengths, openArmChainDuration_replicate]
  simp [halfPieces]

/-- Physical gluing of the consecutive half-period pieces of one
whole-period arm, given its two outer endpoints. -/
theorem lintegral_wholeArmPinnedChain (L : SideLength) {β : ℝ} (hβ : 0 < β) (k : ℕ)
    (e : LabelledEndpoints ⟨1, L⟩)
    {f : OpenArmChainSample ⟨1, L⟩ (wholeArmPinnedLengths hβ k).length → ℝ≥0∞}
    (hf : Measurable f) :
    let d : {t : ℝ // 0 < t} := ⟨β / 2, by positivity⟩
    let lengths := wholeArmPinnedLengths hβ k
    let t := (halfPieces k : ℝ) * (β / 2)
    bridgeEndpointKernel ⟨1, L⟩ t (fun _ ↦ 1) e *
      (∫⁻ ω, f (openArmChainCut ⟨1, L⟩ d lengths ω) ∂freePinnedPathLaw ⟨1, L⟩ t e) =
        lintegral_openArmPinnedChain ⟨1, L⟩ d lengths e f := by
  intro d lengths t
  have hT : (openArmChainDuration d lengths).val = t := wholeArmPinnedLengths_duration hβ k
  exact hT ▸ lintegral_openArmChainCut ⟨1, L⟩ d lengths e hf

/-- The elapsed time of a whole-period piece is its piece number plus
its local time, in units of half a period. -/
theorem wholeArmPinnedPieceTime_physical {β : ℝ} (hβ : 0 < β) (k : ℕ)
    (i : Fin ((wholeArmPinnedLengths hβ k).length + 1)) (s : Time) :
    let d : {t : ℝ // 0 < t} := ⟨β / 2, by positivity⟩
    ((halfPieces k : ℝ) * (β / 2)) *
        (openArmChainPieceTime d (wholeArmPinnedLengths hβ k) i s : ℝ) =
      ((i.val : ℝ) + (s : ℝ)) * (β / 2) := by
  intro d
  have hT := openArmChainPieceTime_physical d (wholeArmPinnedLengths hβ k) i s
  rw [show (openArmChainDuration d (wholeArmPinnedLengths hβ k)).val =
    (halfPieces k : ℝ) * (β / 2) from wholeArmPinnedLengths_duration hβ k] at hT
  exact hT.trans (openArmChainPieceElapsed_replicate d (2 * k) i s)

/-- Reading either arm from its anchor, the chain clock agrees with
the original chronological segment slot. The outgoing slot is traversed
from its right endpoint to its left endpoint. -/
theorem wholeArmPinnedPieceTime_eq_slotClock {β : ℝ} (hβ : 0 < β) (k : ℕ)
    (incoming : Bool) (i : Fin (halfPieces k)) (s : Time) :
    let d : {t : ℝ // 0 < t} := ⟨β / 2, by positivity⟩
    let i' := i.cast (wholeArmPinnedLengths_length hβ k).symm
    let duration := (halfPieces k : ℝ) * (β / 2)
    let elapsed := duration * (openArmChainPieceTime d (wholeArmPinnedLengths hβ k) i' s : ℝ)
    (if incoming then -duration + elapsed else duration - elapsed) =
      wholeCutTime β k (wholeArmPieceIndex k (incoming, i)).val +
        (if incoming then (s : ℝ) else 1 - (s : ℝ)) * (β / 2) := by
  intro d i' duration elapsed
  have hElapsed : elapsed = ((i.val : ℝ) + (s : ℝ)) * (β / 2) :=
    wholeArmPinnedPieceTime_physical hβ k i' s
  rw [hElapsed]
  cases incoming with
  | false =>
      have hi := i.isLt
      have hOne : 1 ≤ 2 * halfPieces k := by unfold halfPieces; omega
      have hIndex : i.val ≤ 2 * halfPieces k - 1 := by omega
      simp only [Bool.false_eq_true, ite_false, wholeCutTime, wholeArmPieceIndex, duration,
        Nat.cast_sub hOne, Nat.cast_sub hIndex, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
      ring
  | true =>
      simp only [ite_true, wholeCutTime, wholeArmPieceIndex, duration]
      ring

/-- The pinned chain clock at an eligible arm piece has the phase of
the concrete original leg-time address used by the cut construction. -/
theorem wholeArmPinnedPieceTime_equalPhase_address {ι : Type*} {β : ℝ}
    (hβ : 0 < β) (σ : Equiv.Perm ι) (k : ℕ) (x : ι)
    (incoming : Bool) (i : Fin (halfPieces k)) (s : Time) :
    let d : {t : ℝ // 0 < t} := ⟨β / 2, by positivity⟩
    let i' := i.cast (wholeArmPinnedLengths_length hβ k).symm
    let duration := (halfPieces k : ℝ) * (β / 2)
    let elapsed := duration * (openArmChainPieceTime d (wholeArmPinnedLengths hβ k) i' s : ℝ)
    let u := (if incoming then (s : ℝ) else 1 - (s : ℝ)) * (β / 2)
    EqualPhase β (if incoming then -duration + elapsed else duration - elapsed)
      (wholePieceLegTimeAddress β σ k x (wholeArmPieceIndex k (incoming, i)).val u).2 := by
  intro d i' duration elapsed u
  have hSlot : (if incoming then -duration + elapsed else duration - elapsed) =
      wholeCutTime β k (wholeArmPieceIndex k (incoming, i)).val + u :=
    wholeArmPinnedPieceTime_eq_slotClock hβ k incoming i s
  rw [hSlot]
  exact wholePieceLegTimeAddress_equalPhase β σ k x (wholeArmPieceIndex k (incoming, i)).val u

end MarkedSegment
end
end BoseEinstein
