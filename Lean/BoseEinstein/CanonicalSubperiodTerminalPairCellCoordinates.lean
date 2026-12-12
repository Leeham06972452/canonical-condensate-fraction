import BoseEinstein.CanonicalSubperiodTerminalPairCellUnary

/-! # Lifting native compact coordinates into a representative naming -/

namespace BoseEinstein

open MeasureTheory ProbabilityTheory Set GoodSiteRouting OpenArmFreezeContext
open scoped ENNReal Classical

noncomputable section

variable (b : Box) (j : CanonicalSubperiodPairStratum b)

local notation "F" => Subtype.val (Sigma.fst (Sigma.fst j))
local notation "s" => Sigma.snd (Sigma.fst j)
local notation "D" => subperiodSplitRecordedMarkSet b F s
local notation "τ" => canonicalRecordedAnchorRepresentative D (Sigma.fst (Sigma.snd j))
local notation "σ" => canonicalRecordedAnchorRepresentative D (Sigma.fst (Sigma.snd (Sigma.snd j)))
local notation "π" => Sigma.snd (Sigma.snd (Sigma.snd j))
local notation "Anchor" => CanonicalSubperiodPairAnchor b j
local notation "Names" => (CanonicalFreeMarks D ≃ Anchor)
local notation "Pos" => Torus b.side
local notation "Obs" => SubperiodFrozenMarkExterior b F
local notation "Live" => {i : Fin b.particles // i ∉ F}
local notation "G" => Obs × (Live → Pos)
local notation "Paired" => CanonicalSubperiodPairFibre b j
local notation "Assignments" => canonicalFreeAssignmentPairNames D τ σ

/-- Each physical pair has one representative live name. -/
def canonicalSubperiodPairLiveName (n : Names) : Anchor ↪ Live where
  toFun := canonicalSubperiodPairNamedRoot b F s τ n
  inj' := by
    intro a a' h
    apply n.symm.injective
    exact Subtype.ext (congrArg (fun i : Live ↦ i.val) h)

/-- The compact set in representative live coordinates. -/
def canonicalSubperiodPairCellNamedRetained (n : Names) {m : ℕ}
    (c : CanonicalSubperiodPairCellCode b j m) : Finset Live :=
  c.1.map (canonicalSubperiodPairLiveName b j n)

local notation "namedR[" n "," c "]" => canonicalSubperiodPairCellNamedRetained b j n c

private theorem pairedName_mem_namedRetained (n : Names) {m : ℕ}
    (c : CanonicalSubperiodPairCellCode b j m) (a : Anchor) :
    canonicalSubperiodPairLiveName b j n a ∈ namedR[n, c] ↔ a ∈ c.1 :=
  Finset.mem_map' (canonicalSubperiodPairLiveName b j n)

/-- Exactly the same retained pairs are indexed by physical anchors or
by representative live names. -/
def canonicalSubperiodPairCellRetainedEquiv (n : Names) {m : ℕ}
    (c : CanonicalSubperiodPairCellCode b j m) : c.1 ≃ namedR[n, c] :=
  Finset.equivMap (canonicalSubperiodPairLiveName b j n) c.1

/-- Convert one actual representative's full live array to physical pair
coordinates, using the checked placement of original names. -/
def canonicalSubperiodPairCellFromNames (n : Names) (p : G) : Paired :=
  canonicalSubperiodPairedPositionReadout b F τ s ((Assignments).symm (π, n)).1 p

theorem measurable_canonicalSubperiodPairCellFromNames (n : Names) :
    Measurable (canonicalSubperiodPairCellFromNames b j n) :=
  measurable_canonicalSubperiodPairedPositionReadout b F τ s ((Assignments).symm (π, n)).1

/-- The coordinate reading of a free physical pair returns its representative
name's position. -/
theorem canonicalSubperiodPairCellFromNames_free (n : Names) (a : Anchor) (p : G) :
    (canonicalSubperiodPairCellFromNames b j n p).2.2 a = p.2 (canonicalSubperiodPairLiveName b j n a) := by
  let ac := (Assignments).symm (π, n)
  have he : (Assignments) ac = (π, n) := (Assignments).apply_symm_apply _
  have hn : canonicalFreeAssignmentAnchorNames D τ ac.1 = n := congrArg (fun x ↦ x.2) he
  exact congrArg (fun e : Names ↦ p.2 (canonicalSubperiodPairNamedRoot b F s τ e a)) hn

/-- The physical exterior forgets exactly the same positions as the split
in representative live coordinates. -/
theorem canonicalSubperiodPairCellRead_eq_of_namedExterior_eq
    (n : Names) {m : ℕ} (c : CanonicalSubperiodPairCellCode b j m) {p p' : G}
    (h : (splitOpenArmRecordedPositions namedR[n, c] p).1 =
      (splitOpenArmRecordedPositions namedR[n, c] p').1) :
    canonicalSubperiodPairCellRead b j c (canonicalSubperiodPairCellFromNames b j n p) =
      canonicalSubperiodPairCellRead b j c (canonicalSubperiodPairCellFromNames b j n p') := by
  let R := namedR[n, c]
  have hObs : p.1 = p'.1 := congrArg (fun e ↦ e.1) h
  have hOutside (i : Live) (hi : i ∉ R) : p.2 i = p'.2 i :=
    congrArg (fun e ↦ e.2 ⟨i, hi⟩) h
  refine Prod.ext hObs (Prod.ext ?_ ?_)
  · funext k
    have hk : k.val ∉ R := by
      intro hIn
      obtain ⟨a, _, ha⟩ := Finset.mem_map.mp hIn
      have hSame := congrArg (fun i : Live ↦ i.val) ha
      exact (n.symm a).property (hSame.symm ▸ k.property)
    exact hOutside k.val hk
  · funext a
    change (canonicalSubperiodPairCellFromNames b j n p).2.2 a.val =
      (canonicalSubperiodPairCellFromNames b j n p').2.2 a.val
    rw [canonicalSubperiodPairCellFromNames_free, canonicalSubperiodPairCellFromNames_free]
    exact hOutside _ (fun ha ↦ a.property ((pairedName_mem_namedRetained b j n c a.val).mp ha))


/-- The native exterior can be read directly from the representative
exterior. The retained variables filled with zero are discarded by this
map, independently of their filler values. -/
def canonicalSubperiodPairCellFromNamedExterior (n : Names) {m : ℕ}
    (c : CanonicalSubperiodPairCellCode b j m) :
    (Obs × ({i : Live // i ∉ namedR[n, c]} → Pos)) → CanonicalSubperiodPairCellFibre b j c :=
  let T := splitOpenArmRecordedPositions (Z := Obs) (X := Pos) namedR[n, c]
  fun e ↦ canonicalSubperiodPairCellRead b j c
    (canonicalSubperiodPairCellFromNames b j n (T.symm (e, 0)))

theorem measurable_canonicalSubperiodPairCellFromNamedExterior (n : Names) {m : ℕ}
    (c : CanonicalSubperiodPairCellCode b j m) :
    Measurable (canonicalSubperiodPairCellFromNamedExterior b j n c) :=
  (measurable_canonicalSubperiodPairCellRead b j c).comp
    ((measurable_canonicalSubperiodPairCellFromNames b j n).comp
      ((splitOpenArmRecordedPositions namedR[n, c]).symm.measurable.comp
        (measurable_id.prodMk measurable_const)))

theorem canonicalSubperiodPairCellFromNamedExterior_split (n : Names) {m : ℕ}
    (c : CanonicalSubperiodPairCellCode b j m) (p : G) :
    canonicalSubperiodPairCellFromNamedExterior b j n c (splitOpenArmRecordedPositions namedR[n, c] p).1 =
      canonicalSubperiodPairCellRead b j c (canonicalSubperiodPairCellFromNames b j n p) := by
  let T := splitOpenArmRecordedPositions (Z := Obs) (X := Pos) namedR[n, c]
  exact canonicalSubperiodPairCellRead_eq_of_namedExterior_eq b j n c
    (congrArg (fun z ↦ z.1) (T.apply_symm_apply ((T p).1, (0 : namedR[n, c] → Pos))))

/-- The native cell marginal is the pushforward of the corresponding
representative marginal, for any joint measure on the named positions. -/
theorem map_canonicalSubperiodPairCellFromNamedExterior
    (n : Names) {m : ℕ} (c : CanonicalSubperiodPairCellCode b j m) (μ : Measure G) :
    ((μ.map (Prod.fst ∘ splitOpenArmRecordedPositions namedR[n, c])).map
      (canonicalSubperiodPairCellFromNamedExterior b j n c)) =
      (μ.map (canonicalSubperiodPairCellFromNames b j n)).map (canonicalSubperiodPairCellRead b j c) := by
  rw [Measure.map_map (measurable_canonicalSubperiodPairCellFromNamedExterior b j n c)
    (measurable_fst.comp (splitOpenArmRecordedPositions namedR[n, c]).measurable),
    Measure.map_map (measurable_canonicalSubperiodPairCellRead b j c)
      (measurable_canonicalSubperiodPairCellFromNames b j n)]
  exact congrArg (fun f ↦ μ.map f) (funext (canonicalSubperiodPairCellFromNamedExterior_split b j n c))

end
end BoseEinstein
