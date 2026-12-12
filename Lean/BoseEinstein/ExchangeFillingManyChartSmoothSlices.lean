import BoseEinstein.ExchangeFillingManyChartPhysicalArmKinetic
import BoseEinstein.ExchangeFillingNativeManyChartRotationSmooth

/-! The actual Cartesian occupation arms of smooth native outputs are smooth periodic tests. -/
namespace BoseEinstein
namespace ExchangeFillingNativeChartFamily

open Set
open scoped BigOperators Classical
noncomputable section

open private exchangeSectorArmSplit_snd_exact from BoseEinstein.ExchangeFillingManyChartPhysicalArmKinetic

variable {C : Type} {I : Type*} [Fintype C] [Fintype I] [DecidableEq I] {L M : SideLength}
local notation "S" => Option (C × Bool)
local notation "Point" => ExchangeFillingManyChartPoint C L M
local notation "Tori" => fun s : S ↦ Torus (outputSpeciesSide L M s)
local notation "Occ" => ExchangeOccupations S (Fintype.card I)
local notation "Coord" => Fin 3 → ℝ
local notation "smoothOrder" => ((⊤ : ℕ∞) : WithTop ℕ∞)
local notation "B[" k "," s "]" => Box.mk ((Subtype.val k) s) (outputSpeciesSide L M s)

omit [DecidableEq I] in
/-- A branchwise smooth wave on the finite torus union is bounded on its entire native domain. -/
theorem exists_bound_outputBranchSmooth {V : (I → Point) → ℂ} (hV : OutputBranchSmooth V) :
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ x, ‖V x‖ ≤ C₀ := by
  let D : Set (I → Coord) := Icc 0 (fun _ _ ↦ max L.val M.val)
  have hD : IsCompact D := isCompact_Icc
  choose c hc using fun s : I → S ↦ hD.exists_bound_of_continuousOn (hV s 0 0).continuous.continuousOn
  refine ⟨∑ s, max 0 (c s), Finset.sum_nonneg (fun _ _ ↦ le_max_left _ _), fun x ↦ ?_⟩
  let s (i : I) : S := match x i with
    | .inl _ => none
    | .inr (c, b, _) => some (c, b)
  let z (i : I) : Coord := match x i with
    | .inl y => localExchangeLift L 0 y
    | .inr (_, _, y) => localExchangeLift M 0 y
  have hBox : z ∈ D := by
    constructor <;> intro i j
    · change (0 : ℝ) ≤ z i j
      rcases h : x i with y | ⟨a, b, y⟩
      · simpa only [z, h, localExchangeLift, localTorusPositionLift] using (liftedCoordinate_mem_Ico L ((y - 0) j)).1
      · simpa only [z, h, localExchangeLift, localTorusPositionLift] using (liftedCoordinate_mem_Ico M ((y - 0) j)).1
    · rcases h : x i with y | ⟨a, b, y⟩
      · simpa only [z, h, localExchangeLift, localTorusPositionLift] using
          (liftedCoordinate_mem_Ico L ((y - 0) j)).2.le.trans (le_max_left L.val M.val)
      · simpa only [z, h, localExchangeLift, localTorusPositionLift] using
          (liftedCoordinate_mem_Ico M ((y - 0) j)).2.le.trans (le_max_right L.val M.val)
  have hEq : (fun i ↦ outputTaggedProject (0 : Torus L) (0 : Torus M) (s i) (z i)) = x := by
    funext i
    rcases h : x i with y | ⟨a, b, y⟩ <;> simp only [s, z, h, outputTaggedProject, localExchangeProject_lift]
  have h := hc s z hBox
  change ‖V (fun i ↦ outputTaggedProject (0 : Torus L) (0 : Torus M) (s i) (z i))‖ ≤ _ at h
  rw [hEq] at h
  exact h.trans ((le_max_right 0 (c s)).trans (Finset.single_le_sum (fun _ _ ↦ le_max_left _ _) (Finset.mem_univ s)))

omit [Fintype C] [Fintype I] [DecidableEq I] in
private theorem outputTaggedProject_zero (s : S) (z : Coord) :
    outputTaggedProject (0 : Torus L) (0 : Torus M) s z = outputPointOfSpecies L M
      ⟨s, (outputSpeciesTorusEquiv s).symm (localTorusPositionProject (outputSpeciesSide L M s) z)⟩ := by
  cases s with
  | none =>
    simp only [outputTaggedProject, outputPointOfSpecies, outputSpeciesTorusEquiv, outputSpeciesSide, localExchangeProject, add_zero]
    rfl
  | some s =>
    rcases s with ⟨c, b⟩
    simp only [outputTaggedProject, outputPointOfSpecies, outputSpeciesTorusEquiv, outputSpeciesSide, localExchangeProject, add_zero]
    rfl

set_option maxHeartbeats 1200000 in
/-- A physical slot slice of the true native smooth output is an ordinary
jointly smooth periodic configuration wave. -/
theorem contDiff_physicalGroupedArmValue (k : Occ) (s : S)
    {V : (I → Point) → ℂ} (hV : OutputBranchSmooth V)
    (y : ExchangeSectorSpectators (X := Tori) k.val s) :
    ContDiff ℝ smoothOrder (fun X : LiftedConfiguration B[k,s] ↦
      physicalGroupedArmValue k s V (projectConfiguration B[k,s] X, y)) := by
  let b := B[k,s]
  let a := physicalGroupedNativeLabel k
  let E := exchangeSectorArmSplit (X := Tori) k.val s
  let x₀ := E.symm ((fun _ ↦ 0), y)
  let lift (X : LiftedConfiguration b) (q : Σ t, Fin (k.val t)) : Coord :=
    if h : q.1 = s then X (cast (congrArg (fun t ↦ Fin (k.val t)) h) q.2)
    else localExchangeLift (outputSpeciesSide L M q.1) 0 (x₀ q.1 q.2)
  have hLift (q : Σ t, Fin (k.val t)) : ContDiff ℝ smoothOrder (fun X : LiftedConfiguration b ↦ lift X q) := by
    by_cases hq : q.1 = s
    · simp only [lift, dite_eq_left hq]
      exact contDiff_apply ℝ Coord _
    · simp only [lift, dite_eq_right hq]
      exact contDiff_const
  have hZ : ContDiff ℝ smoothOrder (fun X : LiftedConfiguration b ↦ fun i ↦ lift X (a.symm i)) :=
    contDiff_pi.2 fun i ↦ hLift (a.symm i)
  have hEq (X : LiftedConfiguration b) :
      (fun i ↦ outputTaggedProject (0 : Torus L) (0 : Torus M) (a.symm i).1 (lift X (a.symm i))) =
        physicalGroupedNativeEmbedding k (E.symm (projectConfiguration b X, y)) := by
    funext i
    obtain ⟨q, rfl⟩ := a.surjective i
    change outputTaggedProject (0 : Torus L) (0 : Torus M) (a.symm (a q)).1 (lift X (a.symm (a q))) =
      physicalGroupedNativeEmbedding k (E.symm (projectConfiguration b X, y)) (physicalGroupedNativeLabel k q)
    rw [Equiv.symm_apply_apply, outputTaggedProject_zero, physicalGroupedNativeEmbedding_apply_label]
    rcases q with ⟨t, i⟩
    by_cases ht : t = s
    · subst t
      simp only [lift, dite_eq_left rfl, cast_eq]
      have hSelected : E.symm (projectConfiguration b X, y) s = projectConfiguration b X :=
        exchangeSectorArmSplit_symm_selected k.val s (projectConfiguration b X, y)
      rw [hSelected]
      rfl
    · simp only [lift, dite_eq_right ht]
      have hSpect (z : Configuration b) : E.symm (z, y) t = y ⟨t, ht⟩ := by
        have h := congrFun (congrArg Prod.snd (E.apply_symm_apply (z, y))) ⟨t, ht⟩
        rw [exchangeSectorArmSplit_snd_exact] at h
        exact h
      have hx₀ : x₀ t = y ⟨t, ht⟩ := hSpect (fun _ ↦ 0)
      have hP := localExchangeProject_lift (outputSpeciesSide L M t) 0 (x₀ t i)
      change localTorusPositionProject (outputSpeciesSide L M t)
        (localExchangeLift (outputSpeciesSide L M t) 0 (x₀ t i)) + 0 = _ at hP
      rw [add_zero] at hP
      rw [hP, hx₀, hSpect]
  change ContDiff ℝ smoothOrder (fun X : LiftedConfiguration b ↦ (Real.sqrt (Fintype.card (ExchangeOccupationFiber k)) : ℂ) *
    V (physicalGroupedNativeEmbedding k (E.symm (projectConfiguration b X, y))))
  simp_rw [← hEq]
  exact contDiff_const.mul ((hV (fun i ↦ (a.symm i).1) 0 0).comp hZ)

/-- A bounded physical output interaction uses the ordinary smooth test of
the same actual occupation wave, with its spectators fixed. -/
def physicalGroupedArmBoundedSmoothTest (k : Occ) (s : S) (w : BoundedRepulsion)
    {V : (I → Point) → ℂ} (hV : OutputBranchSmooth V)
    (y : ExchangeSectorSpectators (X := Tori) k.val s) : SmoothTest B[k,s] (.bounded w) :=
  SmoothTest.ofContDiff _ _ (fun x ↦ physicalGroupedArmValue k s V (x, y))
    (contDiff_physicalGroupedArmValue k s hV y) (Set.subset_univ _)

set_option maxHeartbeats 1300000 in
/-- Permutations within a physical occupation arm leave its actual slice unchanged. -/
theorem physicalGroupedArmValue_symmetric (k : Occ) (s : S)
    {V : (I → Point) → ℂ} (hV : ∀ (σ : Equiv.Perm I) x, V (x ∘ σ) = V x)
    (y : ExchangeSectorSpectators (X := Tori) k.val s)
    (σ : Equiv.Perm (Fin (k.val s))) (X : Configuration B[k,s]) :
    physicalGroupedArmValue k s V (relabelConfiguration B[k,s] σ X, y) =
      physicalGroupedArmValue k s V (X, y) := by
  let e := physicalGroupedNativeLabel k
  let E := exchangeSectorArmSplit (X := Tori) k.val s
  let W := E.symm (X, y)
  let W' := E.symm (relabelConfiguration B[k,s] σ X, y)
  let P : ∀ t : S, Equiv.Perm (Fin (k.val t)) := Function.update (fun _ ↦ Equiv.refl _) s σ
  let τ : Equiv.Perm I := e.symm.trans ((Equiv.sigmaCongrRight P).trans e)
  have hW (t : S) (j : Fin (k.val t)) : W' t j = W t (P t j) := by
    by_cases ht : t = s
    · subst t
      simp only [W, W', E, exchangeSectorArmSplit_symm_selected, P, Function.update_self,
        relabelConfiguration_apply]
    · have h1 : W t = y ⟨t, ht⟩ := by
        have h := congrFun (congrArg Prod.snd (E.apply_symm_apply (X, y))) ⟨t, ht⟩
        rw [exchangeSectorArmSplit_snd_exact] at h
        exact h
      have h2 : W' t = y ⟨t, ht⟩ := by
        have h := congrFun (congrArg Prod.snd (E.apply_symm_apply (relabelConfiguration B[k,s] σ X, y))) ⟨t, ht⟩
        rw [exchangeSectorArmSplit_snd_exact] at h
        exact h
      simp [h1, h2, P, Function.update_of_ne ht]
  have hPerm (q : Σ t, Fin (k.val t)) : τ (e q) = e ⟨q.1, P q.1 q.2⟩ := by
    simp only [τ, Equiv.trans_apply, Equiv.symm_apply_apply]
    rfl
  have hJoin : physicalGroupedNativeEmbedding k W' = physicalGroupedNativeEmbedding k W ∘ τ := by
    funext i
    obtain ⟨q, rfl⟩ := e.surjective i
    rw [Function.comp_apply, hPerm, physicalGroupedNativeEmbedding_apply_label,
      physicalGroupedNativeEmbedding_apply_label, hW]
  change (Real.sqrt (Fintype.card (ExchangeOccupationFiber k)) : ℂ) * V (physicalGroupedNativeEmbedding k W') =
    (Real.sqrt (Fintype.card (ExchangeOccupationFiber k)) : ℂ) * V (physicalGroupedNativeEmbedding k W)
  rw [hJoin, hV]

end
end ExchangeFillingNativeChartFamily
end BoseEinstein
