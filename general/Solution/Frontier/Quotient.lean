module

public import Solution.Frontier.VirtualCuts
import Mathlib.Tactic

/-! A frontier quotient retains all physical label positions. Internal
positions become loops and one additional position holds the virtual edge. -/

public section
noncomputable section
open Finset
set_option autoImplicit false
set_option maxHeartbeats 850000
attribute [local instance] Classical.propDecidable

namespace WeightedECSS.Frontier
open Graph

inductive QuotientExits (G : Graph) (C : Shore G) (X : Edges G)
  | empty (eq : X = ∅)
  | pair (e f : E G) (ne : e ≠ f) (eq : X = {e,f})
      (left : e ∈ G.cut univ C) (right : f ∈ G.cut univ C)

structure QuotientData where
  G : Graph
  C : Shore G
  X : Edges G
  members : Finset (Shore G)
  part : Partition C members
  enough : 2 ≤ members.card
  member : Fin members.card → Shore G
  member_injective : Function.Injective member
  member_mem : ∀ i, member i ∈ members
  member_exists : ∀ F ∈ members, ∃ i, member i = F
  route : V G → Fin members.card
  route_mem : ∀ v ∈ C, v ∈ member (route v)
  exits : QuotientExits G C X

namespace QuotientData

variable (q : QuotientData)

abbrev Id (q : QuotientData) := Fin q.members.card

@[expose] def zero : q.Id := ⟨0,by have := q.enough; omega⟩

@[expose] def foldShore (S : Finset q.Id) : Shore q.G := (S.image q.member).biUnion id

lemma foldShore_subset (S : Finset q.Id) : q.foldShore S ⊆ q.C := by
  intro v hv
  obtain ⟨F,hF,hvF⟩ := mem_biUnion.mp hv
  obtain ⟨j,_,rfl⟩ := mem_image.mp hF
  exact q.part.inside (q.member_mem j) hvF

lemma route_in {v : V q.G} (hv : v ∈ q.C) (S : Finset q.Id) : v ∈ q.foldShore S ↔ q.route v ∈ S := by
  have hSub : S.image q.member ⊆ q.members := fun _ h => by
    obtain ⟨i,_,rfl⟩ := mem_image.mp h
    exact q.member_mem i
  change v ∈ (S.image q.member).biUnion id ↔ _
  rw [q.part.cut_owner (q.member_mem (q.route v)) hSub (q.route_mem v hv)]
  exact ⟨fun h => by
      obtain ⟨i,hi,he⟩ := mem_image.mp h
      exact q.member_injective he ▸ hi,
    mem_image_of_mem q.member⟩

lemma foldShore_of_image {𝓢 : Finset (Shore q.G)} (h : 𝓢 ⊆ q.members) :
    ∃ S : Finset q.Id, S.image q.member = 𝓢 := by
  let S := (univ : Finset q.Id).filter (fun i => q.member i ∈ 𝓢)
  refine ⟨S,?_⟩
  ext F
  refine ⟨?_,?_⟩
  · intro hm
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hm
    exact (mem_filter.mp hj).2
  · intro hF
    obtain ⟨j,rfl⟩ := q.member_exists F (h hF)
    exact mem_image.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,hF⟩,rfl⟩

abbrev Label (q : QuotientData) := Fin (q.G.m+1)

@[expose] def physical (e : E q.G) : q.Label := e.castAdd 1

@[expose] def virtual : q.Label := Fin.last q.G.m

@[expose] def inter : Edges q.G := q.G.interCluster q.C q.members

@[expose] def virtEnds : q.Id × q.Id :=
  match q.exits with
  | .empty _ => (q.zero,q.zero)
  | .pair e f _ _ _ _ => (q.route (insideEnd q.G q.C e),q.route (insideEnd q.G q.C f))

@[expose] def ends (i : q.Label) : q.Id × q.Id := Fin.addCases (fun e =>
  if e ∈ q.inter then (q.route (q.G.ends e).1,q.route (q.G.ends e).2) else (q.zero,q.zero))
    (fun _ => q.virtEnds) i

@[expose] def price (d : Guide q.G) (I : Edges q.G) (i : q.Label) : ℚ := Fin.addCases
  (fun e => if e ∈ q.inter \ I then d e else 0) (fun _ => 0) i

@[reducible, expose] def graph (d : Guide q.G) (I : Edges q.G) (hd : ∀ e, 0 ≤ d e) : Graph where
  n := q.members.card
  m := q.G.m+1
  ends := q.ends
  c := q.price d I
  nonneg := fun i => by refine Fin.addCases (fun e => ?_) (fun _ => ?_) i <;> simp [price,Fin.addCases_left,Fin.addCases_right,apply_ite,hd]

@[expose] def guide (g : Guide q.G) (i : q.Label) : ℚ := Fin.addCases
  (fun e => if e ∈ q.inter then g e else 0) (fun _ => 0) i

@[expose] def bought (H : Finset q.Label) : Edges q.G := q.inter.filter fun e => q.physical e ∈ H

@[expose] def terminalMask : Finset q.Id := univ.filter fun i => 1 < (q.member i).card

@[expose] def installed (I : Edges q.G) : Finset q.Label := insert q.virtual ((I ∩ q.inter).image q.physical)

lemma phys_inj : Function.Injective q.physical := fun _ _ h => Fin.ext (congrArg (fun e : q.Label => e.val) h)

lemma phys_ne_virt (e : E q.G) : q.physical e ≠ q.virtual := by
  intro he
  have h := congrArg (fun i : q.Label => i.val) he
  exact e.isLt.ne h

lemma physical_crossing {d : Guide q.G} {I : Edges q.G} {hd : ∀ e, 0 ≤ d e} (S : Finset q.Id) (e : E q.G) :
    q.physical e ∈ (q.graph d I hd).cut univ S ↔ e ∈ q.G.cut q.inter (q.foldShore S) := by
  rw [(q.graph d I hd).mem_cut_iff,q.G.mem_cut_iff]
  have hEnds : (q.graph d I hd).ends (q.physical e) =
      if e ∈ q.inter then (q.route (q.G.ends e).1,q.route (q.G.ends e).2) else (q.zero,q.zero) := by
    change q.ends (q.physical e) = _
    rw [ends,physical,Fin.addCases_left]
  by_cases he : e ∈ q.inter
  · have hOn : e ∈ q.G.internal univ q.C := (mem_filter.mp he).1
    have hVertices := (mem_filter.mp hOn).2
    rw [hEnds,ite_eq_left he,q.route_in hVertices.1 S,q.route_in hVertices.2 S]
    simp [he]
  · have hLoop : (q.graph d I hd).ends (q.physical e) = (q.zero,q.zero) := hEnds.trans (ite_eq_right he)
    rw [hLoop]
    simp [he]

lemma virtual_crossing {d : Guide q.G} {I : Edges q.G} {hd : ∀ e, 0 ≤ d e} (S : Finset q.Id) :
    (if q.virtual ∈ (q.graph d I hd).cut univ S then 1 else 0) = q.G.virtualCross q.X (q.foldShore S) := by
  cases hChoice : q.exits with
  | pair e f hne hX he hf =>
    have heIn := (exit_ends he).1
    have hfIn := (exit_ends hf).1
    have hEnds : q.ends q.virtual = (q.route (insideEnd q.G q.C e),q.route (insideEnd q.G q.C f)) := by
      change _ = _
      rw [ends,virtual,show Fin.last q.G.m = (0 : Fin 1).natAdd q.G.m from rfl,Fin.addCases_right,virtEnds,hChoice]
    rw [hX,virtualCross_pair hne he hf (q.foldShore_subset S)]
    have hI : q.virtual ∈ (q.graph d I hd).cut univ S ↔
        ¬ (insideEnd q.G q.C e ∈ q.foldShore S ↔ insideEnd q.G q.C f ∈ q.foldShore S) := by
      rw [(q.graph d I hd).mem_cut_iff]
      change (q.virtual ∈ univ ∧ ¬ ((q.ends q.virtual).1 ∈ S ↔ (q.ends q.virtual).2 ∈ S)) ↔ _
      rw [hEnds,q.route_in heIn S,q.route_in hfIn S]
      simp
    by_cases h' : q.virtual ∈ (q.graph d I hd).cut univ S
    · rw [ite_eq_left h',ite_eq_left (hI.mp h')]
    · rw [ite_eq_right h',ite_eq_right (fun hs => h' (hI.mpr hs))]
  | empty hX =>
    rw [hX,virtualCross_empty]
    have he : (q.graph d I hd).ends q.virtual = (q.zero,q.zero) := by
      change q.ends q.virtual = _
      rw [ends,virtual,show Fin.last q.G.m = (0 : Fin 1).natAdd q.G.m from rfl,Fin.addCases_right,virtEnds,hChoice]
    have hn : q.virtual ∉ (q.graph d I hd).cut univ S := by
      rw [(q.graph d I hd).mem_cut_iff,he]
      simp
    rw [ite_eq_right hn]

end QuotientData
end WeightedECSS.Frontier
