import BoseEinstein.WarmTransportCrossedHeldCosts

/-! The rejection probability is unchanged by the crossed held refinement. -/

namespace BoseEinstein

open MeasureTheory ProbabilityTheory Set GoodSiteRouting OpenArmFreezeContext OAI.HardSphere
open scoped Classical ENNReal

open private warmTransportCrossedRetainedAnchors_eq_stratum warmTransportCrossedRetainedAnchors_no_reserve
  from BoseEinstein.WarmTransportCrossedHeldNamedAssembly
open private nonempty_warmTransportCrossedRootNames from BoseEinstein.WarmTransportCrossedEndpointLabelLaw
open private warmTransportReserveSelected from BoseEinstein.WarmTransportReservedEnvironment

noncomputable section

set_option quotPrecheck false
set_option maxHeartbeats 2100000
set_option synthInstance.maxHeartbeats 180000

variable {b : Box} {T : Temperature} {k : ℕ} (v : Interaction) (r reg clearance : ℝ) (cap visitors : ℕ)
  {base depth : ℕ} (hb : 4 ≤ base) (x y : ℕ → Child base) (quota : ℕ)

local notation "X" => Torus b.side
local notation "B" => WarmTransportClosedBranch b
local notation "Tag" => WholePeriodCanonicalRecordTag b T k
local notation "rep" => wholePeriodCanonicalRecordRepresentative b T k
local notation "Ω" => WarmTransportClosedEnvironment b T k
local notation "Path" => WarmRouteOutput base depth x y
local notation "reject" => (WarmRouteOutput.rejected : Path)
local notation "Q" => ({reject} : Set Path)
local notation "In[" i "]" => CanonicalAvailableAnchors (rep i).recorded (rep i).1
local notation "Out[" i "]" => CanonicalAvailableAnchors (rep i).recorded (rep i).2.1
local notation "Cross[" i "]" => In[i] ≃ Out[i]
local notation "base[" i "," c "]" => (rep i).warmTransportCrossedOrbitRepresentative c
local notation "st[" i "," c "]" => (rep i).crossedStitch (base[i,c]).1 (base[i,c]).2
local notation "C[" i "," c "]" => (st[i,c]).PhysicalFreezeBranchRecord (rep i).tag.frozen
local notation "reserve[" i "]" => (rep i).warmTransportCrossedReservedAnchor
local notation "t[" i "," c "]" => (rep i).warmTransportCrossedAuxiliaryTag (base[i,c]).1 (base[i,c]).2 reserve[i]
local notation "active[" i "," c "]" => (rep i).warmTransportCrossedFreeMark (base[i,c]).1 (base[i,c]).2
local notation "J[" a "]" => WarmTransportReservedSelection b T k a
local notation "tag[" a "," i "]" => warmTransportReservedTag b T k a i
local notation "embed[" a "," i "]" => warmTransportFreeRootClosedEnvironment b T k a tag[a,i]
local notation "P[" q "," i "," c "]" =>
  wholePeriodCanonicalTerminalSelectedRecord v r reg clearance cap visitors (rep i) (base[i,c]).1 (base[i,c]).2 q
local notation "R[" q "," a "," i "]" => warmTransportReservedPhysicalBranch b T k v r reg clearance cap visitors q a i
local notation "route[" i "," c "]" =>
  (rep i).warmTransportCrossedPhysicalRouteKernel (depth := depth) hb x y (base[i,c]).1 (base[i,c]).2 r quota
local notation "closedRoute" => warmTransportRetainedPhysicalKernel b T k r quota (depth := depth) hb x y
local notation "HeldIndex" => WarmTransportCrossedHeldSourceIndex b T k
local notation "heldRoute" => warmTransportCrossedHeldSourceFibreRoute (b := b) (T := T) (k := k) r (depth := depth) hb x y quota
local notation "ret[" i "," c "," sites "," z "]" => (rep i).warmTransportCrossedRetainedAnchors c r sites z
local notation "H[" i "," c "," sites "]" => (rep i).warmTransportCrossedHeldEmpty c r sites
local notation "ν[" q "," sites "," i "," c "," j "]" =>
  (rep i).warmTransportCrossedHeldFibreMeasure c v r reg clearance cap visitors q sites j

include v reg clearance cap visitors in
private theorem warmTransportCrossedPhysicalRouteKernel_eq_rejected_of_empty (q : ℝ) (i : Tag) (c : Cross[i])
    {sites : Set X} (hSubset : torusMeshCell b.side (ancestor x depth) ⊆ sites) (hQuota : 1 < quota)
    (z : C[i,c]) (hz : z ∈ H[i,c,sites]) : route[i,c] z = Measure.dirac reject := by
  let home := torusMeshCell b.side (ancestor x depth)
  let p := rep i
  let st := st[i,c]
  let t := t[i,c]
  have hEmptySite : st.warmTransportRetainedMovingSet t r sites z.1.1 = ∅ := by
    have h := hz
    change z ∈ {z : C[i,c] | ret[i,c,sites,z] = ∅} at h
    erw [warmTransportCrossedRetainedAnchors_eq_stratum p c r sites ∅] at h
    exact h.trans (Finset.map_empty _)
  have hEmptyHome : st.warmTransportRetainedMovingSet t r home z.1.1 = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro j hj
    obtain ⟨hF, hRoot, hSel, hh, hNear⟩ := (Finset.mem_filter.mp hj).2
    have hMem : j ∈ st.warmTransportRetainedMovingSet t r sites z.1.1 :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hF, hRoot, hSel, hSubset hh, hNear⟩
    exact Finset.notMem_empty _ (hEmptySite ▸ hMem)
  have hObserved : st.warmTransportObservedTerminalCount t.frozen r t.selection home univ z ≤ 1 := by
    simpa only [OpenArmWholePeriodStitch.warmTransportMovingObservedTerminalCount, hEmptyHome,
      Finset.sum_empty, zero_add] using (st.warmTransportObservedTerminalCount_moving_bounds t r home univ z).2
  let n := Classical.choice (nonempty_warmTransportCrossedRootNames p reserve[i])
  let idx : WarmTransportCrossedReservedSourceIndex b T k := ⟨i, c, n⟩
  obtain ⟨f, _, hObs, hRoute⟩ := exists_measurePreserving_warmTransportCrossedReservedSource_readout
    v r reg clearance cap visitors (depth := depth) hb x y quota q idx
  have hLarge : (1 : ℝ≥0∞) < (quota : ℝ≥0∞) := by exact_mod_cast hQuota
  rw [← hRoute z]
  apply warmTransportRetainedPhysicalKernel_eq_dirac_of_start_shortage b T k r quota hb x y
  exact (hObs home univ z).trans_le hObserved |>.trans_lt hLarge

set_option maxHeartbeats 3400000 in
private theorem lintegral_warmTransportCrossedPhysicalRoute_rejected_eq_held (q : ℝ) (i : Tag) (c : Cross[i])
    {sites : Set X} (hSites : MeasurableSet sites)
    (hSubset : torusMeshCell b.side (ancestor x depth) ⊆ sites) (hQuota : 1 < quota) :
    (∫⁻ z, route[i,c] z Q ∂P[q,i,c]) = P[q,i,c] (H[i,c,sites]) +
      ∑ j : (rep i).WarmTransportCrossedHeldIndex, ∫⁻ e, heldRoute (.inr ⟨i, c, j⟩) e Q ∂ν[q,sites,i,c,j] := by
  let p := rep i
  let st := st[i,c]
  let t := t[i,c]
  let J₀ := p.WarmTransportCrossedHeldIndex
  let P : Measure C[i,c] := P[q,i,c]
  let J (j : Option J₀) : Finset In[i] := j.elim ∅ Subtype.val
  let cell (j : Option J₀) : Set C[i,c] := {z | ret[i,c,sites,z] = J j}
  let g (z : C[i,c]) := route[i,c] z Q
  have hQ : MeasurableSet Q := MeasurableSet.singleton _
  have hG : Measurable g := (route[i,c]).measurable_coe hQ
  have hJ : Function.Injective J := by
    intro u w h
    rcases u with _ | u <;> rcases w with _ | w
    · rfl
    · exact False.elim (w.property.1.ne_empty h.symm)
    · exact False.elim (u.property.1.ne_empty h)
    · exact congrArg some (Subtype.ext h)
  have hDisj : Pairwise (fun j j' ↦ Disjoint (cell j) (cell j')) := by
    intro j j' hne
    exact Set.disjoint_left.mpr fun _ hz hz' ↦ hne (hJ (hz.symm.trans hz'))
  have hC (j : Option J₀) : MeasurableSet (cell j) := by
    change MeasurableSet {z : C[i,c] | ret[i,c,sites,z] = J j}
    erw [warmTransportCrossedRetainedAnchors_eq_stratum p c r sites (J j)]
    exact st.measurableSet_warmTransportClosedRetainedStratum t r hSites _
  have hCover : (⋃ j, cell j) = univ := by
    ext z
    refine iff_of_true ?_ (mem_univ z)
    by_cases h : (ret[i,c,sites,z]).Nonempty
    · exact mem_iUnion.mpr ⟨some ⟨ret[i,c,sites,z], h, warmTransportCrossedRetainedAnchors_no_reserve p c r sites z⟩, rfl⟩
    · exact mem_iUnion.mpr ⟨none, Finset.not_nonempty_iff_eq_empty.mp h⟩
  have hCells : P = ∑ j : Option J₀, P.restrict (cell j) := by
    rw [← Measure.sum_fintype, ← Measure.restrict_iUnion hDisj hC, hCover, Measure.restrict_univ]
  have hEmpty : (∫⁻ z in cell none, g z ∂P) = P (H[i,c,sites]) := by
    calc
      _ = ∫⁻ _z in cell none, (1 : ℝ≥0∞) ∂P := by
        apply lintegral_congr_ae
        filter_upwards [ae_restrict_mem (hC none)] with z hz
        change route[i,c] z Q = _
        rw [warmTransportCrossedPhysicalRouteKernel_eq_rejected_of_empty v r reg clearance cap visitors hb x y quota
          q i c hSubset hQuota z hz, Measure.dirac_apply_of_mem (mem_singleton _)]
      _ = _ := by rw [lintegral_one, Measure.restrict_apply_univ]; rfl
  change (∫⁻ z, g z ∂P) = P (H[i,c,sites]) + _
  conv_lhs => rw [hCells, lintegral_finsetSum_measure, Fintype.sum_option]
  rw [hEmpty]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  let order := p.warmTransportCrossedHeldOrder j
  let mark := order.trans active[i,c]
  let hRoot := p.warmTransportCrossedAuxiliaryTag_notMem (base[i,c]).1 (base[i,c]).2 order reserve[i]
    (p.warmTransportCrossedHeldOrder_noReserve j)
  let e := st.warmTransportOrderedClosedRoute t mark hRoot
  let g₀ := fun h ↦ heldRoute (.inr ⟨i, c, j⟩) h Q
  have hG₀ : Measurable g₀ := (heldRoute (.inr ⟨i, c, j⟩)).measurable_coe hQ
  have hStrata : cell (some j) = st.warmTransportClosedRetainedStratum t r sites (j.val.map active[i,c]) :=
    warmTransportCrossedRetainedAnchors_eq_stratum p c r sites j.val
  change (∫⁻ z in cell (some j), g z ∂P) =
    ∫⁻ h, g₀ h ∂(((P.restrict (st.warmTransportClosedRetainedStratum t r sites (j.val.map active[i,c]))).map e).map Prod.fst)
  erw [lintegral_map hG₀ measurable_fst, lintegral_map (hG₀.comp measurable_fst) e.measurable, ← hStrata]
  apply lintegral_congr
  intro z
  exact congrArg (fun μ : Measure Path ↦ μ Q)
    (p.warmTransportCrossedPhysicalRouteKernel_eq_heldPhysicalKernel hb x y (base[i,c]).1 (base[i,c]).2 r quota
      order reserve[i] (p.warmTransportCrossedHeldOrder_noReserve j) z)

local notation "w[" α "," m "]" => wholePeriodCanonicalNormalization b v T *
  ENNReal.ofReal (cuttingLabelProbability (fun _ ↦ α) m)
local notation "W[" α "," i "]" => warmTransportCrossedHeldWeight v α i
local notation "Sec[" q "," a "," i "]" => warmTransportReservedSectionMeasure b T k v r reg clearance cap visitors q a i
local notation "inactive[" α "," q "]" => ∑ a : B, w[α,a.2.2] * (Sec[q,a,.inl ()] univ +
  ∑ i : WarmTransportUnreservedSelection b T k a, Sec[q,a,.inr (.inl i)] univ)

set_option maxHeartbeats 3300000 in
private theorem lintegral_warmTransportOriginalPhysicalRoute_rejected_eq_weighted (α q : ℝ) {sites : Set X}
    (hSites : MeasurableSet sites) (hSubset : torusMeshCell b.side (ancestor x depth) ⊆ sites) (hQuota : 1 < quota) :
    (∫⁻ z, closedRoute z Q ∂warmTransportClosedEnvironmentMeasure b T k v r reg clearance cap visitors α q) =
      inactive[α,q] + ∑ a : B, w[α,a.2.2] * ∑ i : J[a],
        ∫⁻ z, closedRoute (embed[a,i] z) Q ∂(R[q,a,i]) := by
  let G := warmTransportReservedHeldRouteKernel b T k r quota (depth := depth) hb x y
  let ρ := warmTransportReservedEnvironmentMeasure b T k v r reg clearance cap visitors α q
  let read := warmTransportReservedHeldRead b T k r sites
  let g (z : WarmTransportReservedEnvironment b T k) := G (read z) Q
  have hQ : MeasurableSet Q := MeasurableSet.singleton _
  have hG : Measurable g := (G.measurable_coe hQ).comp (measurable_warmTransportReservedHeldRead b T k r hSites)
  have hMap := map_warmTransportReserveEnvironment b T k v r reg clearance cap visitors α q
  change (warmTransportClosedEnvironmentMeasure b T k v r reg clearance cap visitors α q).map
    (warmTransportReserveEnvironment b T k) = ρ at hMap
  have hIntegral : (∫⁻ z, closedRoute z Q ∂warmTransportClosedEnvironmentMeasure b T k v r reg clearance cap visitors α q) =
      ∫⁻ z, g z ∂ρ := by
    rw [← hMap, lintegral_map hG (measurable_warmTransportReserveEnvironment b T k)]
    apply lintegral_congr
    intro z
    exact congrArg (fun μ : Measure Path ↦ μ Q)
      (warmTransportReservedHeldRouteKernel_read_reserveEnvironment b T k r quota hb x y hSubset hQuota z).symm
  rw [hIntegral]
  unfold ρ warmTransportReservedEnvironmentMeasure
  rw [lintegral_deletionSigmaEnvironment _ _ hG, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [← mul_add]
  congr 1
  let gA (z : WarmTransportReservedBranchRecord b T k a) := g ⟨a, z⟩
  have hA : Measurable gA := hG.comp (measurableEmbedding_deletionSigmaMk a).measurable
  change (∫⁻ z, gA z ∂warmTransportReservedBranchMeasure b T k v r reg clearance cap visitors q a) = _
  rw [warmTransportReservedBranchMeasure, lintegral_deletionSigmaEnvironment _ _ hA]
  simp only [one_mul, Fintype.sum_sum_type, Fintype.sum_unique]
  have hNoMark (z : WarmTransportReservedSectionRecord b T k a (.inl ())) : gA ⟨.inl (), z⟩ = 1 := by
    change (Measure.dirac reject : Measure Path) Q = _
    exact Measure.dirac_apply_of_mem (mem_singleton _)
  have hNoFree (i : WarmTransportUnreservedSelection b T k a)
      (z : WarmTransportReservedSectionRecord b T k a (.inr (.inl i))) : gA ⟨.inr (.inl i), z⟩ = 1 := by
    change (Measure.dirac reject : Measure Path) Q = _
    exact Measure.dirac_apply_of_mem (mem_singleton _)
  have hFree (i : J[a]) (z : WarmTransportReservedSectionRecord b T k a (.inr (.inr i))) :
      gA ⟨.inr (.inr i), z⟩ = closedRoute (embed[a,i] z) Q :=
    congrArg (fun μ : Measure Path ↦ μ Q)
      (warmTransportReservedHeldRouteKernel_read_reserved b T k r quota hb x y hSubset hQuota a i z)
  simp only [hNoMark, hNoFree, hFree, lintegral_one, add_assoc]
  rfl

local notation "sourceRoute" => warmTransportCrossedHeldSourceRoute (b := b) (T := T) (k := k) r (depth := depth) hb x y quota
local notation "M[" α "," q "," sites "]" => warmTransportCrossedHeldSourceMeasure (T := T) (k := k)
  v r reg clearance cap visitors α q sites

set_option maxHeartbeats 3900000 in
/-- The complete crossed held source, including its pure-rejection
coordinate, has exactly the original recursive rejection probability. -/
theorem lintegral_warmTransportCrossedHeldSource_rejected_eq_original (α q : ℝ) {sites : Set X}
    (hSites : MeasurableSet sites) (hSubset : torusMeshCell b.side (ancestor x depth) ⊆ sites) (hQuota : 1 < quota)
    (hProb : IsProbabilityMeasure (warmTransportClosedEnvironmentMeasure b T k v r reg clearance cap visitors α q)) :
    (∫⁻ z, sourceRoute z Q ∂M[α,q,sites]) =
      ∫⁻ z, closedRoute z Q ∂warmTransportClosedEnvironmentMeasure b T k v r reg clearance cap visitors α q := by
  have hQ : MeasurableSet Q := MeasurableSet.singleton _
  have hCost := sum_warmTransportCrossedReservedSource_lintegral_readout (b := b) (T := T) (k := k) v r reg clearance cap visitors
    (depth := depth) hb x y quota α q (home := univ) (U := univ) MeasurableSet.univ MeasurableSet.univ
    (g := fun m : ℝ≥0∞ × Measure Path ↦ m.2 Q) ((Measure.measurable_coe hQ).comp measurable_snd)
  rw [lintegral_warmTransportOriginalPhysicalRoute_rejected_eq_weighted (b := b) (T := T) (k := k) v r reg clearance cap visitors hb x y quota
    α q hSites hSubset hQuota, ← hCost]
  simp_rw [lintegral_warmTransportCrossedPhysicalRoute_rejected_eq_held (b := b) (T := T) (k := k) v r reg clearance cap visitors hb x y quota
    q _ _ hSites hSubset hQuota, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  have hG : Measurable (fun z ↦ sourceRoute z Q) := (sourceRoute).measurable_coe hQ
  rw [warmTransportCrossedHeldSourceMeasure, lintegral_deletionSigmaEnvironment _ _ hG, Fintype.sum_sum_type]
  let rejectedWeight := warmTransportCrossedHeldSourceWeight (T := T) (k := k) v r reg clearance cap visitors α q sites (.inl ())
  have hRejected : (∫⁻ z, sourceRoute ⟨.inl (), z⟩ Q ∂
      warmTransportCrossedHeldSourceFibreMeasure (T := T) (k := k) v r reg clearance cap visitors q sites (.inl ())) = 1 := by
    change (∫⁻ _z : Unit, (Measure.dirac reject : Measure Path) Q ∂(Measure.dirac () : Measure Unit)) = _
    rw [Measure.dirac_apply_of_mem (mem_singleton _), lintegral_one, Measure.dirac_apply_of_mem (mem_univ _)]
  simp only [Fintype.sum_unique, hRejected, mul_one]
  change rejectedWeight + (∑ z : WarmTransportCrossedHeldActiveIndex b T k,
      W[α,z.1] * ∫⁻ e, heldRoute (.inr z) e Q ∂ν[q,sites,z.1,z.2.1,z.2.2]) = _
  have hActive : (∑ z : WarmTransportCrossedHeldActiveIndex b T k,
      W[α,z.1] * ∫⁻ e, heldRoute (.inr z) e Q ∂ν[q,sites,z.1,z.2.1,z.2.2]) =
    ∑ i : Tag, ∑ c : Cross[i], ∑ j : (rep i).WarmTransportCrossedHeldIndex,
      W[α,i] * ∫⁻ e, heldRoute (.inr ⟨i, c, j⟩) e Q ∂ν[q,sites,i,c,j] := by
    simp only [Fintype.sum_sigma]
    exact Finset.sum_congr (by ext i; simp only [Finset.mem_univ]) (fun _ _ ↦ rfl)
  unfold rejectedWeight
  rw [warmTransportCrossedHeldSourceWeight_rejected_eq v r reg clearance cap visitors α q hSites hProb, hActive]
  simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  abel

private theorem integral_one_sub_routeAcceptance_eq_rejected_toReal {E D : Type*}
    [MeasurableSpace E] [MeasurableSpace D] (μ : Measure E) (L : Kernel E D) [IsMarkovKernel L]
    {rejected : Set D} (hRejected : MeasurableSet rejected) :
    (∫ e, 1 - warmTransportRouteAcceptance L (Prod.snd ⁻¹' rejectedᶜ) e ∂μ) =
      (∫⁻ e, L e rejected ∂μ).toReal := by
  have hPoint (e : E) : 1 - warmTransportRouteAcceptance L (Prod.snd ⁻¹' rejectedᶜ) e = (L e rejected).toReal := by
    change 1 - (L e).real rejectedᶜ = (L e rejected).toReal
    rw [measureReal_compl hRejected, probReal_univ, sub_sub_cancel]
    rfl
  simp_rw [hPoint]
  exact integral_toReal ((L.measurable_coe hRejected).aemeasurable)
    (Filter.Eventually.of_forall fun e ↦ measure_lt_top (L e) rejected)

/-- The real route rejection cost used in deletion comparison is exactly
the original full-closed-law cost on the normalized crossed held source. -/
theorem integral_one_sub_warmTransportCrossedHeldSource_acceptance_eq_original (α q : ℝ) {sites : Set X}
    (hSites : MeasurableSet sites) (hSubset : torusMeshCell b.side (ancestor x depth) ⊆ sites) (hQuota : 1 < quota)
    (hProb : IsProbabilityMeasure (warmTransportClosedEnvironmentMeasure b T k v r reg clearance cap visitors α q)) :
    (∫ z, 1 - warmTransportRouteAcceptance sourceRoute (Prod.snd ⁻¹' Qᶜ) z ∂M[α,q,sites]) =
      ∫ z, 1 - warmTransportRouteAcceptance closedRoute (Prod.snd ⁻¹' Qᶜ) z
        ∂warmTransportClosedEnvironmentMeasure b T k v r reg clearance cap visitors α q := by
  let _ : IsMarkovKernel sourceRoute := by unfold warmTransportCrossedHeldSourceRoute; infer_instance
  simp_rw [integral_one_sub_routeAcceptance_eq_rejected_toReal _ _ (MeasurableSet.singleton reject)]
  rw [lintegral_warmTransportCrossedHeldSource_rejected_eq_original v r reg clearance cap visitors hb x y quota
    α q hSites hSubset hQuota hProb]

end
end BoseEinstein
