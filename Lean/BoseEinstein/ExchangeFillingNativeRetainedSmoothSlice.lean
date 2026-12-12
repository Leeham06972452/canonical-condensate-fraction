import BoseEinstein.ExchangeFillingNativeRetainedKineticLimit
import BoseEinstein.ExchangeFillingNativeDerivativeSymmetry

/-! Smoothness and bosonic symmetry of the actual retained arm slices. -/

namespace BoseEinstein

open Filter Set MeasureTheory
open scoped ENNReal BigOperators Topology
noncomputable section

open private exchangeFibresFin exchangeFibresFin_species exchangeJoinSector_apply_equiv
  exchangeOccupationRepresentative exchangeOccupationRepresentative_spec from BoseEinstein.ExchangeFillingFockReblockingWave
open private exchangeFillingOutputTag exchangeFillingOutputLift exchangeFillingOutputProject_lift
  from BoseEinstein.ExchangeFillingNativeDerivativeLp
open private exchangeSectorArmSplit_snd_apply from BoseEinstein.ExchangeFillingNativeArmKinetic

local notation "smoothOrder" => ((⊤ : ℕ∞) : WithTop ℕ∞)

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable (L M : SideLength)

local notation "Point" => ExchangeFillingChartPoint L M M
local notation "Tori" => exchangeFillingOutputTorus L M
local notation "Occupations" => ExchangeOccupations (Option Bool) (Fintype.card ι)

private theorem nativeOfTagged_transport {r s : Option Bool} (h : r = s) (x : Tori r) :
    exchangeFillingNativeOfTagged L M ⟨s, h ▸ x⟩ = exchangeFillingNativeOfTagged L M ⟨r, x⟩ := by
  subst s
  rfl

omit [DecidableEq ι] in
private theorem exchangeFillingNativeJoinSector_apply (a : ι → Option Bool)
    (k : Occupations) (ha : exchangeOccupation a = k)
    (x : ExchangeSectorPositions Tori k.val) (q : Σ s, Fin (k.val s)) :
    exchangeFillingNativeAssignmentEmbed L M a (exchangeJoinSector a k ha x) (exchangeFibresFin a k ha q) =
      exchangeFillingNativeOfTagged L M ⟨q.1, x q.1 q.2⟩ := by
  unfold exchangeFillingNativeAssignmentEmbed
  rw [exchangeJoinSector_apply_equiv]
  exact nativeOfTagged_transport L M (exchangeFibresFin_species a k ha q).symm (x q.1 q.2)

private theorem exchangeFillingChartProject_lift_nativeTagged (o : Torus L) (p : Torus M)
    (s : Option Bool) (x : Tori s) :
    exchangeFillingChartProject o p p s (exchangeFillingOutputLift o p (exchangeFillingNativeOfTagged L M ⟨s, x⟩)) =
      exchangeFillingNativeOfTagged L M ⟨s, x⟩ := by
  have h : exchangeFillingOutputTag (exchangeFillingNativeOfTagged L M ⟨s, x⟩) = s := by
    cases s with
    | none => rfl
    | some b => cases b <;> rfl
  simpa only [h] using exchangeFillingOutputProject_lift o p (exchangeFillingNativeOfTagged L M ⟨s, x⟩)

private theorem exchangeFillingRetainedChartProject_translate (o : Torus L) (p : Torus M) (x : Fin 3 → ℝ) :
    exchangeFillingChartProject o p p (some true) (x + localExchangeLift M p 0) =
      exchangeFillingNativeOfTagged L M ⟨some true, localTorusPositionProject M x⟩ := by
  change (Sum.inl (Sum.inr (localExchangeProject M p (x + localExchangeLift M p 0))) : Point) = _
  have h := localExchangeProject_lift M p (0 : Torus M)
  change localTorusPositionProject M (localExchangeLift M p 0) + p = 0 at h
  simp only [localExchangeProject, localTorusPositionProject_add, add_assoc, h, add_zero,
    exchangeFillingNativeOfTagged]

set_option maxHeartbeats 1500000 in
/-- Each actual retained arm of a branchwise smooth native output is
smooth in its periodic position coordinates with its spectators fixed. -/
theorem exchangeFillingNativeRetainedArmValue_smooth
    (o : Torus L) (p : Torus M) {V : (ι → Point) → ℂ} (hV : ExchangeFillingChartSmooth o p p V)
    (k : Occupations) (y : ExchangeSectorSpectators (X := Tori) k.val (some true)) :
    let b : Box := ⟨k.val (some true), M⟩
    ContDiff ℝ smoothOrder (fun X : LiftedConfiguration b ↦
      exchangeFillingNativeReblockedArmValue L M V k (some true) (projectConfiguration b X, y)) := by
  intro b
  let a := exchangeOccupationRepresentative k
  let ha := exchangeOccupationRepresentative_spec k
  let e := exchangeFibresFin a k ha
  let E := exchangeSectorArmSplit (X := Tori) k.val (some true)
  let X₀ := E.symm (fun _ ↦ (0 : Torus M), y)
  let lift (X : LiftedConfiguration b) (q : Σ s, Fin (k.val s)) : Fin 3 → ℝ :=
    if h : q.1 = some true then X (cast (congrArg (fun s ↦ Fin (k.val s)) h) q.2) + localExchangeLift M p 0 else
      exchangeFillingOutputLift o p (exchangeFillingNativeOfTagged L M ⟨q.1, X₀ q.1 q.2⟩)
  have hLift (q : Σ s, Fin (k.val s)) : ContDiff ℝ smoothOrder (fun X : LiftedConfiguration b ↦ lift X q) := by
    by_cases hq : q.1 = some true
    · simp only [lift, dite_eq_left hq]
      exact (contDiff_apply ℝ (Fin 3 → ℝ) (cast (congrArg (fun s ↦ Fin (k.val s)) hq) q.2)).add contDiff_const
    · simp only [lift, dite_eq_right hq]
      exact contDiff_const
  have hZ : ContDiff ℝ smoothOrder (fun X : LiftedConfiguration b ↦ fun i ↦ lift X (e.symm i)) :=
    contDiff_pi.2 fun i ↦ hLift (e.symm i)
  have hEq (X : LiftedConfiguration b) :
      (fun i ↦ exchangeFillingChartProject o p p (a i) (lift X (e.symm i))) =
        exchangeFillingNativeAssignmentEmbed L M a (exchangeJoinSector a k ha (E.symm (projectConfiguration b X, y))) := by
    funext i
    obtain ⟨q, rfl⟩ := e.surjective i
    have hsp := exchangeFibresFin_species a k ha q
    change exchangeFillingChartProject o p p (a (e q)) (lift X (e.symm (e q))) = _
    rw [e.symm_apply_apply, exchangeFillingNativeJoinSector_apply, hsp]
    obtain ⟨s, i⟩ := q
    by_cases hs : s = some true
    · subst s
      simp only [lift, dite_eq_left rfl, cast_eq]
      rw [exchangeFillingRetainedChartProject_translate, exchangeSectorArmSplit_symm_selected]
      rfl
    · simp only [lift, dite_eq_right hs, exchangeFillingChartProject_lift_nativeTagged]
      have hA : E.symm (projectConfiguration b X, y) s = y ⟨s, hs⟩ := by
        have h := congrFun (congrArg Prod.snd (E.apply_symm_apply (projectConfiguration b X, y))) ⟨s, hs⟩
        rw [exchangeSectorArmSplit_snd_apply] at h
        exact h
      have hB : X₀ s = y ⟨s, hs⟩ := by
        have h := congrFun (congrArg Prod.snd (E.apply_symm_apply ((fun _ ↦ (0 : Torus M)), y))) ⟨s, hs⟩
        rw [exchangeSectorArmSplit_snd_apply] at h
        exact h
      rw [hA, hB]
  change ContDiff ℝ smoothOrder (fun X : LiftedConfiguration b ↦
    (Real.sqrt (Fintype.card (ExchangeOccupationFiber k)) : ℂ) *
      V (exchangeFillingNativeAssignmentEmbed L M a (exchangeJoinSector a k ha (E.symm (projectConfiguration b X, y)))))
  simp_rw [← hEq]
  exact contDiff_const.mul ((hV a).comp hZ)

/-- The pointwise actual retained arm slice is a smooth test for any
bounded repulsion on the retained torus. -/
def exchangeFillingNativeBoundedRetainedSmoothTest
    (o : Torus L) (p : Torus M) {V : (ι → Point) → ℂ} (hV : ExchangeFillingChartSmooth o p p V)
    (k : Occupations) (w : BoundedRepulsion) (y : ExchangeSectorSpectators (X := Tori) k.val (some true)) :
    SmoothTest ⟨k.val (some true), M⟩ (.bounded w) :=
  SmoothTest.ofContDiff _ _ (fun X ↦ exchangeFillingNativeReblockedArmValue L M V k (some true) (X, y))
    (exchangeFillingNativeRetainedArmValue_smooth L M o p hV k y) (Set.subset_univ _)

set_option maxHeartbeats 1300000 in
/-- Permuting only the retained particles leaves their actual slice
unchanged when the native output is bosonic. -/
theorem exchangeFillingNativeRetainedArmValue_symmetric
    {V : (ι → Point) → ℂ} (hV : ∀ (σ : Equiv.Perm ι) x, V (x ∘ σ) = V x)
    (k : Occupations) (y : ExchangeSectorSpectators (X := Tori) k.val (some true))
    (σ : Equiv.Perm (Fin (k.val (some true)))) (X : Configuration ⟨k.val (some true), M⟩) :
    exchangeFillingNativeReblockedArmValue L M V k (some true)
        (relabelConfiguration ⟨k.val (some true), M⟩ σ X, y) =
      exchangeFillingNativeReblockedArmValue L M V k (some true) (X, y) := by
  let a := exchangeOccupationRepresentative k
  let ha := exchangeOccupationRepresentative_spec k
  let e := exchangeFibresFin a k ha
  let E := exchangeSectorArmSplit (X := Tori) k.val (some true)
  let W := E.symm (X, y)
  let W' := E.symm (relabelConfiguration ⟨k.val (some true), M⟩ σ X, y)
  let P : ∀ s : Option Bool, Equiv.Perm (Fin (k.val s)) := Function.update (fun _ ↦ Equiv.refl _) (some true) σ
  let τ : Equiv.Perm ι := e.symm.trans ((Equiv.sigmaCongrRight P).trans e)
  have hW (s : Option Bool) (j : Fin (k.val s)) : W' s j = W s (P s j) := by
    by_cases hs : s = some true
    · subst s
      simp only [W, W', E, exchangeSectorArmSplit_symm_selected, P, Function.update_self,
        relabelConfiguration_apply]
      rfl
    · have h1 : W s = y ⟨s, hs⟩ := by
        have h := congrFun (congrArg Prod.snd (E.apply_symm_apply (X, y))) ⟨s, hs⟩
        rw [exchangeSectorArmSplit_snd_apply] at h
        exact h
      have h2 : W' s = y ⟨s, hs⟩ := by
        have h := congrFun (congrArg Prod.snd (E.apply_symm_apply
          (relabelConfiguration ⟨k.val (some true), M⟩ σ X, y))) ⟨s, hs⟩
        rw [exchangeSectorArmSplit_snd_apply] at h
        exact h
      simp [h1, h2, P, Function.update_of_ne hs]
  have hPerm (q : Σ s, Fin (k.val s)) : τ (e q) = e ⟨q.1, P q.1 q.2⟩ := by
    simp only [τ, Equiv.trans_apply, Equiv.symm_apply_apply]
    rfl
  have hJoin : exchangeFillingNativeAssignmentEmbed L M a (exchangeJoinSector a k ha W') =
      exchangeFillingNativeAssignmentEmbed L M a (exchangeJoinSector a k ha W) ∘ τ := by
    funext i
    obtain ⟨q, rfl⟩ := e.surjective i
    rw [Function.comp_apply, hPerm, exchangeFillingNativeJoinSector_apply, exchangeFillingNativeJoinSector_apply, hW]
  change (Real.sqrt (Fintype.card (ExchangeOccupationFiber k)) : ℂ) *
    V (exchangeFillingNativeAssignmentEmbed L M a (exchangeJoinSector a k ha W')) =
    (Real.sqrt (Fintype.card (ExchangeOccupationFiber k)) : ℂ) *
      V (exchangeFillingNativeAssignmentEmbed L M a (exchangeJoinSector a k ha W))
  rw [hJoin, hV]

end
end BoseEinstein
