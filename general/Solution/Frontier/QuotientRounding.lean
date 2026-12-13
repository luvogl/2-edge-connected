module

public import Solution.Frontier.RemovalCuts
public import Solution.Frontier.QuotientDeletionMass
public import Solution.Frontier.ScaledCaps
import Mathlib.Tactic

/-! A bypass for each selected deficient cut is enough to use the scaled
quotient purchase. Its extra cost is charged to the physical guide. -/

public section
noncomputable section
open Finset
set_option autoImplicit false
set_option maxHeartbeats 850000
attribute [local instance] Classical.propDecidable

namespace WeightedECSS.Frontier.QuotientData
open Graph

variable (q : QuotientData) (d g : Guide q.G) (I : Edges q.G) (hd : ∀ e, 0 ≤ d e)

@[expose] def heavy : Edges q.G :=
  (q.G.internal univ q.C).filter (fun e => (98 : ℚ)/100 ≤ g e)

lemma heavy_inside : q.heavy g ⊆ q.G.internal univ q.C := filter_subset _ _

@[expose] def supplied (r : Removal q.G (q.heavy g))
    (a : DeficientSplit (subdivided q.G (q.heavy g)) (subdividedPoint q.G (q.heavy g) (realPoint g))
      (extendedShore q.G (q.heavy g) q.C) r.expanded) : Prop :=
  let L := originalPart q.G (q.heavy g) a.left
  let R := originalPart q.G (q.heavy g) a.right
  (I ∩ r.remaining (linksBetween q.G L R)).Nonempty ∨
    (q.G.cut q.X r.physical = ∅ ∧ q.G.virtualCross q.X L = 1)

private lemma lifted_supply (r : Removal q.G (q.heavy g)) (S T : Shore q.G) (hS : S.Nonempty) (hT : T.Nonempty)
    (hST : S ∪ T = q.C \ r.physical) (hDis : Disjoint S T)
    (hLow : q.G.mass (realPoint g) (r.remaining (linksBetween q.G S T)) < 1/100)
    (hBypass : ∀ a, q.supplied g I r a) :
    (I ∩ r.remaining (linksBetween q.G S T)).Nonempty ∨
      (q.G.cut q.X r.physical = ∅ ∧ q.G.virtualCross q.X S = 1) := by
  let a := r.liftDeficient (q.heavy_inside g) hST hDis (realPoint g) hS hT hLow
  have h := hBypass a
  change (I ∩ r.remaining (linksBetween q.G
      (originalPart q.G (q.heavy g) (coloredShore _ (r.lifted S T) .left))
      (originalPart q.G (q.heavy g) (coloredShore _ (r.lifted S T) .right)))).Nonempty ∨
      (q.G.cut q.X r.physical = ∅ ∧ q.G.virtualCross q.X
        (originalPart q.G (q.heavy g) (coloredShore _ (r.lifted S T) .left)) = 1) at h
  rwa [r.orig_left,r.orig_right hDis] at h

private lemma cut_erase (G : Graph) (B : Edges G) (f : E G) (S : Shore G) :
    G.cut (B.erase f) S = (G.cut B S).erase f := by
  ext e
  simp only [G.mem_cut_iff,mem_erase]
  tauto

private lemma folds_partition (S : Finset q.Id) (hS : (q.graph d I hd).proper S) :
    (q.foldShore S).Nonempty ∧ (q.C \ q.foldShore S).Nonempty ∧
      q.foldShore S ∪ (q.C \ q.foldShore S) = q.C ∧ Disjoint (q.foldShore S) (q.C \ q.foldShore S) := by
  refine ⟨q.foldShore_nonempty hS.1,?_,?_,disjoint_sdiff⟩
  · rw [← q.foldShore_opposite]
    apply q.foldShore_nonempty
    exact nonempty_iff_ne_empty.mpr fun h => hS.2 ((sdiff_eq_empty_iff_subset.mp h) |> univ_subset_iff.mp)
  · rw [union_comm,sdiff_union_of_subset (q.foldShore_subset S)]

private lemma heavy_test
    (hSupply : ∀ e, ∀ h : e ∈ q.heavy g, e ∈ q.inter → ∀ a, q.supplied g I (.subdivision e h) a)
    (S : Finset q.Id) (hS : (q.graph d I hd).proper S) (f : q.Label)
    (hf : f ∈ (q.graph d I hd).cut univ S) (hBig : (98 : ℚ)/100 ≤ q.guide g f) :
    ((((q.graph d I hd).cut univ S).erase f) ∩ q.installed I).Nonempty ∨
      (1 : ℚ)/100 ≤ ∑ e ∈ ((q.graph d I hd).cut univ S).erase f,q.guide g e := by
  revert hf hBig
  refine Fin.addCases ?_ ?_ f
  · intro e he hBig
    change (98 : ℚ)/100 ≤ q.guide g (q.physical e) at hBig
    change q.physical e ∈ (q.graph d I hd).cut univ S at he
    have hInter := (q.bought_label (((q.G.mem_cut_iff _ _ _).mp ((q.mem_physical_cut d I hd S e).mp he)).1)).1
    rw [q.guide_physical,ite_eq_left hInter] at hBig
    have hHeavy : e ∈ q.heavy g := mem_filter.mpr ⟨(mem_filter.mp hInter).1,hBig⟩
    by_cases h : (1 : ℚ)/100 ≤ ∑ i ∈ ((q.graph d I hd).cut univ S).erase (q.physical e),q.guide g i
    · exact Or.inr h
    · apply Or.inl
      let U := q.foldShore S
      let W := q.C \ U
      let r : Removal q.G (q.heavy g) := .subdivision e hHeavy
      have hEq : (∑ i ∈ ((q.graph d I hd).cut univ S).erase (q.physical e),q.guide g i) =
          ∑ i ∈ (linksBetween q.G U W).erase e,g i := by
        rw [← cut_erase,q.mass_cut d I hd,q.bought_erase,cut_erase,q.physical_cut_between]
      have hLow : q.G.mass (realPoint g) (r.remaining (linksBetween q.G U W)) < 1/100 := by
        rw [hEq] at h
        change (∑ i ∈ (linksBetween q.G U W).erase e,(g i : ℝ)) < 1/100
        have hR := (Rat.cast_lt (K := ℝ)).mpr (lt_of_not_ge h)
        push_cast at hR
        exact hR
      obtain ⟨hU,hW,hUW,hDis⟩ := q.folds_partition d I hd S hS
      have hUW' : U ∪ W = q.C \ r.physical := by change _ = q.C \ ∅; rw [sdiff_empty]; exact hUW
      rcases q.lifted_supply g I r U W hU hW hUW' hDis hLow (hSupply e hHeavy hInter) with ⟨j,hj⟩ | ⟨_,hVirt⟩
      · obtain ⟨hjI,hjNe,hjEdge⟩ := (mem_inter.mp hj).1, (mem_erase.mp (mem_inter.mp hj).2).1, (mem_erase.mp (mem_inter.mp hj).2).2
        have hCut : j ∈ q.G.cut q.inter U := by rwa [q.physical_cut_between]
        have hCross : q.physical j ∈ (q.graph d I hd).cut univ S := by
          apply (q.mem_physical_cut d I hd S j).mpr
          rwa [q.bought_univ]
        have hjQ := ((q.G.mem_cut_iff _ _ _).mp hCut).1
        exact ⟨q.physical j,mem_inter.mpr ⟨mem_erase.mpr ⟨q.phys_inj.ne_iff.mpr hjNe,hCross⟩,
          (q.installed_physical I hjQ).mpr hjI⟩⟩
      · change q.G.virtualCross q.X (q.foldShore S) = 1 at hVirt
        have hv : q.virtual ∈ (q.graph d I hd).cut univ S := by
          by_contra hn
          have hEq := q.virtual_crossing (d := d) (I := I) (hd := hd) S
          simp [hn,hVirt] at hEq
        exact ⟨q.virtual,mem_inter.mpr ⟨mem_erase.mpr ⟨(q.phys_ne_virt e).symm,hv⟩,mem_insert_self _ _⟩⟩
  · intro i _ hBig
    have hi : i.natAdd q.G.m = q.virtual := by rw [show i = (0 : Fin 1) from Subsingleton.elim _ _]; rfl
    rw [hi,q.guide_virtual] at hBig
    norm_num at hBig

private lemma deletion_test
    (hSupply : ∀ v ∈ q.terminalMask, ∀ a, q.supplied g I (.cluster (q.member v)) a)
    (v : q.Id) (hv : v ∈ q.terminalMask) (S : Finset q.Id) (hS : S.Nonempty) (hV : v ∉ S)
    (hOther : ∃ w, w ≠ v ∧ w ∉ S) :
    (deleteCut (q.graph d I hd) univ v S ∩ q.installed I).Nonempty ∨
      (1 : ℚ)/100 ≤ ∑ e ∈ deleteCut (q.graph d I hd) univ v S,q.guide g e := by
  by_cases h : (1 : ℚ)/100 ≤ ∑ e ∈ deleteCut (q.graph d I hd) univ v S,q.guide g e
  · exact Or.inr h
  · apply Or.inl
    let U := q.foldShore S
    let W := q.foldShore ((univ.erase v) \ S)
    let r : Removal q.G (q.heavy g) := .cluster (q.member v)
    have hW : W.Nonempty := by
      obtain ⟨w,hn,hw⟩ := hOther
      exact q.foldShore_nonempty ⟨w,mem_sdiff.mpr ⟨mem_erase.mpr ⟨hn,mem_univ _⟩,hw⟩⟩
    have hW' : W = (q.C \ q.member v) \ U := q.foldShore_after v S hV
    have hCover : U ∪ W = q.C \ r.physical := by
      change U ∪ W = q.C \ q.member v
      rw [hW',union_comm,sdiff_union_of_subset (q.foldShore_subset_after v S hV)]
    have hDis : Disjoint U W := hW'.symm ▸ disjoint_sdiff
    have hEq : (∑ e ∈ deleteCut (q.graph d I hd) univ v S,q.guide g e) =
        ∑ e ∈ linksBetween q.G U W,g e := by
      rw [q.mass_delete d I hd,q.bought_univ,q.physical_delete_between v S hV]
    have hLow : q.G.mass (realPoint g) (r.remaining (linksBetween q.G U W)) < 1/100 := by
      rw [hEq] at h
      change (∑ e ∈ linksBetween q.G U W,(g e : ℝ)) < 1/100
      have hR := (Rat.cast_lt (K := ℝ)).mpr (lt_of_not_ge h)
      push_cast at hR
      exact hR
    rcases q.lifted_supply g I r U W (q.foldShore_nonempty hS) hW hCover hDis hLow (hSupply v hv) with ⟨j,hj⟩ | ⟨hAvoid,hVirt⟩
    · have hJ : j ∈ q.G.cut (q.G.internal q.inter (q.C \ q.member v)) U := by
        rw [q.physical_delete_between v S hV]
        exact (mem_inter.mp hj).2
      have hCut : q.physical j ∈ deleteCut (q.graph d I hd) univ v S := by
        apply (q.physical_delete d I hd univ v S j).mpr
        rwa [q.bought_univ]
      have hBetween := (mem_filter.mp (((q.G.mem_cut_iff _ _ _).mp hJ).1)).1
      exact ⟨q.physical j,mem_inter.mpr ⟨hCut,(q.installed_physical I hBetween).mpr (mem_inter.mp hj).1⟩⟩
    · exact ⟨q.virtual,mem_inter.mpr ⟨q.virtual_delete_of_cross d I hd univ v S (mem_univ _) hAvoid hVirt,mem_insert_self _ _⟩⟩

theorem round_quotient (hBox : q.G.boxed (realPoint g)) (hC : borderMass q.G (realPoint g) q.C ≤ 201/100)
    (hI : I ⊆ q.inter)
    (hHeavy : ∀ e, ∀ h : e ∈ q.heavy g, e ∈ q.inter → ∀ a, q.supplied g I (.subdivision e h) a)
    (hDelete : ∀ v ∈ q.terminalMask, ∀ a, q.supplied g I (.cluster (q.member v)) a) :
    ∃ B, MachineSelective.runs (frameWord (graphWord (q.graph d I hd)) (setWord q.terminalMask)) (setWord B) ∧
      q.G.joinsFrontier q.C q.X q.members (q.bought B) ∧
      (q.G.cost d (q.bought B) : ℝ) ≤
        400 * (∑ e ∈ q.inter, (d e : ℝ) * (g e : ℝ)) + (q.G.cost d I : ℝ) := by
  have hg (e : E q.G) : 0 ≤ g e := Rat.cast_nonneg.mp (hBox.1 e).1
  have hNon (e : q.Label) : 0 ≤ q.guide g e := by
    refine Fin.addCases (fun j => ?_) (fun i => ?_) e
    · change 0 ≤ q.guide g (q.physical j)
      rw [q.guide_physical]
      split <;> first | exact hg _ | exact le_rfl
    · have hi : i.natAdd q.G.m = q.virtual := by rw [show i = (0 : Fin 1) from Subsingleton.elim _ _]; rfl
      rw [hi,q.guide_virtual]
  obtain ⟨B,hRun,hIntegral,hCost,hCuts⟩ := scaled_purchase (q.graph d I hd) q.terminalMask (q.guide g)
    (q.installed I) q.enough hNon (q.installed_free d I hd)
    (q.ordinary_mass_lower d I hd g hBox hC) (q.heavy_test d g I hd hHeavy) (q.deletion_test d g I hd hDelete)
  have hInclude : q.installed I ⊆ B := (q.installed_free d I hd).trans hIntegral.2
  refine ⟨B,hRun,q.joins_of_quotient d I hd hIntegral.1 (hInclude (mem_insert_self _ _)) hCuts,?_⟩
  rw [q.price_bought_add_installed d I hd B hI hInclude,Rat.cast_add]
  linarith only [hCost,q.spend_le d I hd g hg]

end WeightedECSS.Frontier.QuotientData
