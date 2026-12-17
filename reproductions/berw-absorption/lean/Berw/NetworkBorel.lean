import Berw.CompactMetricVague

/-!
A countable-network criterion for Borel compatibility of countable products.
A network need not consist of ambient open sets; this is useful for countable
Borel covers by second-countable compact strata.
-/

namespace Berw.Phase84Host

open Filter MeasureTheory Set TopologicalSpace
open scoped Topology

set_option autoImplicit false
set_option maxHeartbeats 400000

/-- A countable network on a topological space: every open set is the union of
its network subsets. -/
def IsNetwork {X : Type*} [TopologicalSpace X] (N : Set (Set X)) : Prop :=
  ∀ U : Set X, IsOpen U → U = ⋃₀ {B ∈ N | B ⊆ U}

/-- A finite partial choice of network sets, indexing a product cylinder. -/
abbrev NetworkCylinderIndex {ι : Type*} (X : ι → Type*)
    [∀ i, TopologicalSpace (X i)] (N : ∀ i, Set (Set (X i))) :=
  Σ F : Finset ι, ∀ i : F, N i

/-- The cylinder determined by a finite partial choice of network sets. -/
def networkCylinder {ι : Type*} {X : ι → Type*}
    [∀ i, TopologicalSpace (X i)] {N : ∀ i, Set (Set (X i))}
    (c : NetworkCylinderIndex X N) : Set (∀ i, X i) :=
  {x | ∀ i : c.1, x (i : ι) ∈ (c.2 i : Set (X (i : ι)))}

/-- Countable Borel networks in each Giry/Borel-compatible coordinate imply
Borel compatibility of the countable product. -/
theorem borelSpace_pi_of_countable_network
    {ι : Type*} [Countable ι] {X : ι → Type*}
    [∀ i, TopologicalSpace (X i)] [∀ i, MeasurableSpace (X i)]
    [∀ i, BorelSpace (X i)]
    (N : ∀ i, Set (Set (X i)))
    (hNcount : ∀ i, (N i).Countable) (hN : ∀ i, IsNetwork (N i))
    (hNmeas : ∀ i, ∀ B ∈ N i, MeasurableSet B) :
    BorelSpace (∀ i, X i) := by
  letI : Countable (NetworkCylinderIndex X N) := by
    haveI (i : ι) : Countable (N i) := (hNcount i).to_subtype
    infer_instance
  have hcyl_meas (c : NetworkCylinderIndex X N) : MeasurableSet (networkCylinder c) := by
    have hset : networkCylinder c = ⋂ i : c.1,
        (fun x : ∀ i, X i => x (i : ι)) ⁻¹' (c.2 i : Set (X (i : ι))) := by
      ext x
      simp only [networkCylinder, Set.mem_setOf_eq, Set.mem_iInter, Set.mem_preimage]
    rw [hset]
    exact MeasurableSet.iInter (fun i =>
      measurable_pi_apply (X := X) (i : ι) (hNmeas (i : ι) (c.2 i) (c.2 i).2))
  have hcyl_count : (Set.range (networkCylinder (X := X) (N := N))).Countable :=
    Set.countable_range _
  have hopen (U : Set (∀ i, X i)) (hU : IsOpen U) : MeasurableSet U := by
    have hcover : U = ⋃₀ {C ∈ Set.range (networkCylinder (X := X) (N := N)) | C ⊆ U} := by
      ext x
      constructor
      · intro hxU
        obtain ⟨F, u, hu, hsub⟩ := isOpen_pi_iff.mp hU x hxU
        have hex (i : ι) (hi : i ∈ F) : ∃ B ∈ N i, x i ∈ B ∧ B ⊆ u i := by
          have hui := (hu i hi).1
          have hx : x i ∈ ⋃₀ {B ∈ N i | B ⊆ u i} := by
            rw [← hN i (u i) hui]
            exact (hu i hi).2
          obtain ⟨B, hB, hxB⟩ := Set.mem_sUnion.mp hx
          exact ⟨B, hB.1, hxB, hB.2⟩
        choose B hBN hxB hBu using hex
        let c : NetworkCylinderIndex X N :=
          ⟨F, fun i => ⟨B (i : ι) i.2, hBN (i : ι) i.2⟩⟩
        refine Set.mem_sUnion.mpr ⟨networkCylinder c, ?_, ?_⟩
        · refine ⟨Set.mem_range_self c, ?_⟩
          intro y hy
          apply hsub
          intro i hi
          exact hBu i hi (hy ⟨i, hi⟩)
        · intro i
          exact hxB i i.2
      · intro hx
        obtain ⟨C, ⟨hCr, hCU⟩, hxC⟩ := Set.mem_sUnion.mp hx
        exact hCU hxC
    rw [hcover]
    refine MeasurableSet.sUnion (hcyl_count.mono (fun C hC => hC.1)) ?_
    intro C hC
    obtain ⟨c, rfl⟩ := hC.1
    exact hcyl_meas c
  letI : OpensMeasurableSpace (∀ i, X i) :=
    opensMeasurableSpace_iff_forall_measurableSet.mpr hopen
  exact ⟨le_antisymm pi_le_borel_pi OpensMeasurableSpace.borel_le⟩

end Berw.Phase84Host

#print axioms Berw.Phase84Host.borelSpace_pi_of_countable_network
