import BoseEinstein.RouteRefinementLaw
import BoseEinstein.GoodSiteRoutingTorus
import BoseEinstein.GoodSiteRoutingVisits

/-!
# Sampled safe routes along a fixed parent path

An edge coordinate is shared by the two parents at its ends. Each parent has
one further coordinate for its waypoint. The local route is a function of the
incident edge coordinates and the waypoint, with prescribed terminal children.
-/

namespace BoseEinstein.GoodSiteRouting

open SimpleGraph

variable {n b m : ℕ}

/-- A periodic coarse path supplies the data of the two matching faces of
each crossed edge. -/
structure RefinementData (n b m : ℕ) where
  parent : Fin (m + 1) → Child n
  injective_parent : Function.Injective parent
  obstacle : Child n → Option (Obstacle b)
  axis : Fin m → Equiv.Perm Axis
  left : Fin m → Fin b
  right : Fin m → Fin b
  cross : ∀ e x, (fineGrid n b).Adj
    (parent e.castSucc, faceChild (axis e) (left e) x)
    (parent e.succ, faceChild (axis e) (right e) x)

/-- Choose matching face parametrizations for a given simple parent sequence. -/
noncomputable def periodicRefinementData (hb : 4 ≤ b) (parent : Fin (m + 1) → Child n)
    (hp : Function.Injective parent) (O : Child n → Option (Obstacle b))
    (hadj : ∀ e : Fin m, (periodicGrid n).Adj (parent e.castSucc) (parent e.succ)) :
    RefinementData n b m := by
  have h (e : Fin m) := exists_periodic_portals (b := b) hb (hadj e)
  choose axis left right cross using h
  exact ⟨parent, hp, O, axis, left, right, cross⟩

namespace RefinementData

variable (R : RefinementData n b m)

/-- A portal draw must give safe children on both ends of the crossing. -/
def portalSet (e : Fin m) : Set (Portal b) :=
  {x | Safe (R.obstacle (R.parent e.castSucc)) (faceChild (R.axis e) (R.left e) x) ∧
    Safe (R.obstacle (R.parent e.succ)) (faceChild (R.axis e) (R.right e) x)}

def waypointSet (i : Fin (m + 1)) : Set (Child b) :=
  {x | Safe (R.obstacle (R.parent i)) x}

theorem portalSet_card (e : Fin m) : b ^ 2 - 8 ≤ (R.portalSet e).ncard :=
  safe_portals_card _ _ _ _ _

theorem waypointSet_card (i : Fin (m + 1)) : b ^ 3 - 8 ≤ (R.waypointSet i).ncard :=
  safe_children_card _

abbrev DrawIndex (m : ℕ) := Sum (Fin m) (Fin (m + 1))

/-- One coordinate for each crossed edge and one coordinate per parent. -/
def Draw : DrawIndex m → Type
  | .inl e => R.portalSet e
  | .inr i => R.waypointSet i

abbrev Sample := (d : DrawIndex m) → R.Draw d

noncomputable instance (d : DrawIndex m) : Fintype (R.Draw d) := by
  classical
  cases d with
  | inl e => exact Fintype.ofFinite (R.portalSet e)
  | inr i => exact Fintype.ofFinite (R.waypointSet i)

theorem draw_nonempty (hb : 4 ≤ b) (d : DrawIndex m) : Nonempty (R.Draw d) := by
  classical
  cases d with
  | inl e =>
    have hh : 16 ≤ b ^ 2 := Nat.pow_le_pow_left hb 2
    obtain ⟨p, hp⟩ : (R.portalSet e).Nonempty := (Set.ncard_pos (s := R.portalSet e)).mp (by
      have := R.portalSet_card e
      omega)
    exact ⟨⟨p, hp⟩⟩
  | inr i =>
    have hh : 64 ≤ b ^ 3 := Nat.pow_le_pow_left hb 3
    obtain ⟨p, hp⟩ : (R.waypointSet i).Nonempty := (Set.ncard_pos (s := R.waypointSet i)).mp (by
      have := R.waypointSet_card i
      omega)
    exact ⟨⟨p, hp⟩⟩

theorem sum_sample_mass (hb : 4 ≤ b) : ∑ ω : R.Sample, routeDrawMass ω = 1 := by
  let _ := R.draw_nonempty hb
  exact sum_routeDrawMass

def leftPortal (e : Fin m) (x : R.portalSet e) : R.waypointSet e.castSucc :=
  ⟨faceChild (R.axis e) (R.left e) x, x.property.1⟩

def rightPortal (e : Fin m) (x : R.portalSet e) : R.waypointSet e.succ :=
  ⟨faceChild (R.axis e) (R.right e) x, x.property.2⟩

def entry (a : R.waypointSet 0) (ω : R.Sample) :
    (i : Fin (m + 1)) → R.waypointSet i :=
  Fin.cases a (fun e ↦ R.rightPortal e (ω (.inl e)))

def exit (z : R.waypointSet (Fin.last m)) (ω : R.Sample) :
    (i : Fin (m + 1)) → R.waypointSet i :=
  Fin.lastCases z (fun e ↦ R.leftPortal e (ω (.inl e)))

private def entryAxis (i : Fin (m + 1)) : Equiv.Perm Axis :=
  Fin.cases (Equiv.refl _) R.axis i

private def exitAxis (i : Fin (m + 1)) : Equiv.Perm Axis :=
  Fin.lastCases (Equiv.refl _) R.axis i

@[simp] theorem entry_zero (a : R.waypointSet 0) (ω : R.Sample) : R.entry a ω 0 = a := by
  simp [entry]

@[simp] theorem entry_succ (a : R.waypointSet 0) (ω : R.Sample) (e : Fin m) :
    R.entry a ω e.succ = R.rightPortal e (ω (.inl e)) := by simp [entry]

@[simp] theorem exit_last (z : R.waypointSet (Fin.last m)) (ω : R.Sample) :
    R.exit z ω (Fin.last m) = z := by simp [exit]

@[simp] theorem exit_castSucc (z : R.waypointSet (Fin.last m)) (ω : R.Sample) (e : Fin m) :
    R.exit z ω e.castSucc = R.leftPortal e (ω (.inl e)) := by simp [exit]

theorem sampled_cross (a : R.waypointSet 0) (z : R.waypointSet (Fin.last m))
    (ω : R.Sample) (e : Fin m) : (fineGrid n b).Adj
      (R.parent e.castSucc, R.exit z ω e.castSucc) (R.parent e.succ, R.entry a ω e.succ) := by
  simpa [leftPortal, rightPortal] using R.cross e (ω (.inl e)).val

private noncomputable def pathFrom (hb : 4 ≤ b) (i : Fin (m + 1))
    (u v w : R.waypointSet i) (e₁ e₂ : Equiv.Perm Axis) : (grid b).Path u v :=
  (exists_safe_path (R.obstacle (R.parent i)) (by omega) u.property v.property w.property e₁ e₂).choose

private theorem pathFrom_spec (hb : 4 ≤ b) (i : Fin (m + 1))
    (u v w : R.waypointSet i) (e₁ e₂ : Equiv.Perm Axis) :
    (R.pathFrom hb i u v w e₁ e₂).val.length ≤ 378 * b ∧
    ∀ c ∈ (R.pathFrom hb i u v w e₁ e₂).val.support,
      Safe (R.obstacle (R.parent i)) c ∧
        (NearAxisTrace e₁ u w c ∨ NearAxisTrace e₂ v w c) :=
  (exists_safe_path (R.obstacle (R.parent i)) (by omega) u.property v.property w.property e₁ e₂).choose_spec

/-- The simple safe path within one parent for a realized sample. -/
noncomputable def localPath (hb : 4 ≤ b) (a : R.waypointSet 0)
    (z : R.waypointSet (Fin.last m)) (i : Fin (m + 1)) (ω : R.Sample) :
    (grid b).Path (R.entry a ω i) (R.exit z ω i) :=
  R.pathFrom hb i (R.entry a ω i) (R.exit z ω i) (ω (.inr i)) (R.entryAxis i) (R.exitAxis i)

noncomputable def localSupport (hb : 4 ≤ b) (a : R.waypointSet 0)
    (z : R.waypointSet (Fin.last m)) (i : Fin (m + 1)) (ω : R.Sample) : List (Child b) :=
  (R.localPath hb a z i ω).val.support

theorem local_path_length (hb : 4 ≤ b) (a : R.waypointSet 0) (z : R.waypointSet (Fin.last m))
    (i : Fin (m + 1)) (ω : R.Sample) : (R.localPath hb a z i ω).val.length ≤ 378 * b :=
  (R.pathFrom_spec hb i _ _ _ _ _).1

theorem local_support_length (hb : 4 ≤ b) (a : R.waypointSet 0) (z : R.waypointSet (Fin.last m))
    (i : Fin (m + 1)) (ω : R.Sample) : (R.localSupport hb a z i ω).length ≤ 378 * b + 1 := by
  rw [localSupport, SimpleGraph.Walk.length_support]
  exact Nat.add_le_add_right (R.local_path_length hb a z i ω) 1

theorem local_path_safe (hb : 4 ≤ b) (a : R.waypointSet 0) (z : R.waypointSet (Fin.last m))
    (i : Fin (m + 1)) (ω : R.Sample) (c : Child b) (hc : c ∈ R.localSupport hb a z i ω) :
    Safe (R.obstacle (R.parent i)) c :=
  ((R.pathFrom_spec hb i _ _ _ _ _).2 c hc).1

end RefinementData

/-- The precise coordinate scope of a route inside one parent. -/
def parentDrawSupport (i : Fin (m + 1)) : Finset (RefinementData.DrawIndex m) :=
  (Finset.univ.filter fun e : Fin m ↦ e.castSucc = i ∨ e.succ = i).disjSum {i}

namespace RefinementData

variable (R : RefinementData n b m)

/-- The realized support depends only on the incident portals and own waypoint. -/
theorem localSupport_congr (hb : 4 ≤ b) (a : R.waypointSet 0) (z : R.waypointSet (Fin.last m))
    (i : Fin (m + 1)) (ω ω' : R.Sample)
    (h : ∀ d ∈ parentDrawSupport i, ω d = ω' d) :
    R.localSupport hb a z i ω = R.localSupport hb a z i ω' := by
  have hin : R.entry a ω i = R.entry a ω' i := by
    cases i using Fin.cases with
    | zero => simp
    | succ e => simp [h (.inl e) (by simp [parentDrawSupport])]
  have hout : R.exit z ω i = R.exit z ω' i := by
    cases i using Fin.lastCases with
    | last => simp
    | cast e => simp [h (.inl e) (by simp [parentDrawSupport])]
  have hw := h (.inr i) (by simp [parentDrawSupport])
  simp only [localSupport, localPath]
  rw [hin, hout, hw]

private def interiorInputSet (i : Fin (m + 1)) (e f : Fin m) : Set (RoutingInputs b) :=
  R.portalSet e ×ˢ (R.portalSet f ×ˢ R.waypointSet i)

private def interiorInputEquiv (i : Fin (m + 1)) (e f : Fin m) :
    R.Draw (.inl e) × (R.Draw (.inl f) × R.Draw (.inr i)) ≃ R.interiorInputSet i e f where
  toFun t := ⟨(t.1.val, t.2.1.val, t.2.2.val), t.1.property, t.2.1.property, t.2.2.property⟩
  invFun t := (⟨t.val.1, t.property.1⟩, ⟨t.val.2.1, t.property.2.1⟩,
    ⟨t.val.2.2, t.property.2.2⟩)
  left_inv _ := rfl
  right_inv _ := rfl

private def interiorEntry (i : Fin (m + 1)) (e : Fin m) (he : e.succ = i)
    (x : R.portalSet e) : R.waypointSet i :=
  ⟨(R.rightPortal e x).val, he ▸ (R.rightPortal e x).property⟩

private def interiorExit (i : Fin (m + 1)) (f : Fin m) (hf : f.castSucc = i)
    (x : R.portalSet f) : R.waypointSet i :=
  ⟨(R.leftPortal f x).val, hf ▸ (R.leftPortal f x).property⟩

private noncomputable def interiorSupport (hb : 4 ≤ b) (i : Fin (m + 1)) (e f : Fin m)
    (he : e.succ = i) (hf : f.castSucc = i) (t : R.interiorInputSet i e f) : List (Child b) :=
  (R.pathFrom hb i (R.interiorEntry i e he ⟨t.val.1, t.property.1⟩)
    (R.interiorExit i f hf ⟨t.val.2.1, t.property.2.1⟩)
    ⟨t.val.2.2, t.property.2.2⟩ (R.axis e) (R.axis f)).val.support

private theorem localSupport_eq_interiorSupport (hb : 4 ≤ b) (a : R.waypointSet 0)
    (z : R.waypointSet (Fin.last m)) (i : Fin (m + 1)) (e f : Fin m)
    (he : e.succ = i) (hf : f.castSucc = i) (ω : R.Sample) :
    R.localSupport hb a z i ω =
      R.interiorSupport hb i e f he hf (R.interiorInputEquiv i e f (ω (.inl e), ω (.inl f), ω (.inr i))) := by
  have hin : R.entry a ω i = R.interiorEntry i e he (ω (.inl e)) := by
    subst i
    simp [interiorEntry]
  have hout : R.exit z ω i = R.interiorExit i f hf (ω (.inl f)) := by
    clear hin he
    subst i
    simp [interiorExit]
  have hein : R.entryAxis i = R.axis e := by simp [← he, entryAxis]
  have heout : R.exitAxis i = R.axis f := by simp [← hf, exitAxis]
  simp only [localSupport, localPath, hein, heout]
  rw [hin, hout]
  rfl

/-- In an interior parent, the independent uniform law on all route draws
gives the `1200 / b²` visit bound for each prescribed child. -/
theorem sample_visit_le (hb : 4 ≤ b) (a : R.waypointSet 0) (z : R.waypointSet (Fin.last m))
    (i : Fin (m + 1)) (e f : Fin m) (he : e.succ = i) (hf : f.castSucc = i) (c : Child b) :
    ∑ ω : R.Sample, (if c ∈ R.localSupport hb a z i ω then routeDrawMass ω else 0) ≤
      1200 / (b : ℝ) ^ 2 := by
  classical
  let T := R.interiorInputSet i e f
  let _ : Fintype T := Fintype.ofFinite _
  let E : Set (RoutingInputs b) := {t | ∃ h : t ∈ T, c ∈ R.interiorSupport hb i e f he hf ⟨t, h⟩}
  let visits (t : T) := c ∈ R.interiorSupport hb i e f he hf t
  have hsub : {t | visits t}.ncard ≤ E.ncard :=
    Set.ncard_le_ncard_of_injOn Subtype.val (fun x hx ↦ ⟨x.property, hx⟩) Subtype.val_injective.injOn
  have hE : ∀ x ∈ E,
       NearAxisTrace (R.axis e) (faceChild (R.axis e) (R.right e) x.1) x.2.2 c ∨
       NearAxisTrace (R.axis f) (faceChild (R.axis f) (R.left f) x.2.1) x.2.2 c := by
    rintro x ⟨hx, hcx⟩
    exact ((R.pathFrom_spec hb i _ _ _ _ _).2 c hcx).2
  have hcount : {t | visits t}.ncard * b ^ 2 ≤ 1200 * T.ncard :=
    (Nat.mul_le_mul_right _ hsub).trans <|
      safe_visit_card hb (R.portalSet e) (R.portalSet f) (R.waypointSet i)
        (R.portalSet_card e) (R.portalSet_card f) (R.waypointSet_card i)
        (R.axis e) (R.axis f) (R.right e) (R.left f) c E hE
  have hne : e ≠ f := by
    intro h
    subst f
    have hv : e.val + 1 = e.val := congrArg Fin.val (he.trans hf.symm)
    omega
  let _ := R.draw_nonempty hb
  let q : R.Draw (.inl e) × (R.Draw (.inl f) × R.Draw (.inr i)) ≃ T := R.interiorInputEquiv i e f
  have hT : 0 < Fintype.card T :=
    Fintype.card_pos_iff.mpr ⟨q (Classical.choice inferInstance, Classical.choice inferInstance,
      Classical.choice inferInstance)⟩
  have hcard : T.ncard = Fintype.card T := Nat.card_eq_fintype_card
  rw [hcard] at hcount
  calc
    _ = ∑ t : T, (if visits t then (Fintype.card T : ℝ)⁻¹ else 0) := by
      have h := routeDrawMass_triple_equiv (Sum.inl_injective.ne hne)
        (Sum.inl_ne_inr : (Sum.inl e : DrawIndex m) ≠ Sum.inr i)
        (Sum.inl_ne_inr : (Sum.inl f : DrawIndex m) ≠ Sum.inr i) q
        (fun t ↦ if visits t then 1 else 0)
      simpa [mul_ite, q, visits, R.localSupport_eq_interiorSupport hb a z i e f he hf] using h
    _ ≤ _ := by simpa using (uniform_visit_le hT (by omega) visits hcount)

theorem sample_interior_visit_le (hb : 4 ≤ b) (a : R.waypointSet 0)
    (z : R.waypointSet (Fin.last m)) (i : Fin (m + 1)) (hzero : i ≠ 0) (hlast : i ≠ Fin.last m)
    (c : Child b) :
    ∑ ω : R.Sample, (if c ∈ R.localSupport hb a z i ω then routeDrawMass ω else 0) ≤
      1200 / (b : ℝ) ^ 2 := by
  have hp : 0 < i.val := Nat.pos_of_ne_zero (fun h ↦ hzero (Fin.ext h))
  have hq : i.val < m := lt_of_le_of_ne (Nat.le_of_lt_succ i.isLt) (fun h ↦ hlast (Fin.ext h))
  let e : Fin m := ⟨i.val - 1, by omega⟩
  let f : Fin m := ⟨i.val, hq⟩
  exact R.sample_visit_le hb a z i e f (Fin.ext (by simp [e]; omega)) (Fin.ext rfl) c

end RefinementData

end BoseEinstein.GoodSiteRouting
