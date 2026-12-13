module

public import Solution.Paths.BlockDefinitions
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Solution.Paths.QuotientBlocks

/-! A path between two neighbors of a deleted vertex gives a common block core. -/

public section
noncomputable section
open Finset
set_option autoImplicit false

namespace WeightedECSS.Graph

variable (G : Graph)

@[expose] def quotientGraph (X : Edges G) : SimpleGraph (Shore G) where
  Adj := G.adjacent X
  symm := ⟨fun _ _ h => adjacent_symm G h⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

lemma induced_preconnected {X : Edges G} {B : Groups G} (hB : G.qConnected X B) :
    ((quotientGraph G X).induce (↑B : Set (Shore G))).Preconnected := by
  classical
  let H := (quotientGraph G X).induce (↑B : Set (Shore G))
  intro a b
  change H.Reachable a b
  by_contra hn
  let S := B.filter (fun u => ∃ p : B, p.val = u ∧ H.Reachable a p)
  have ha : a.val ∈ S := mem_filter.mpr ⟨a.property,a,rfl,SimpleGraph.Reachable.refl _⟩
  have hb : b.val ∉ S := by
    intro hb
    obtain ⟨_,p,hp,hr⟩ := mem_filter.mp hb
    exact hn (Subtype.ext hp ▸ hr)
  obtain ⟨u,hu,v,hv,hadj⟩ := hB S (filter_subset _ _) ⟨a.val,ha⟩ (fun h => hb (h.symm ▸ b.property))
  obtain ⟨_,p,hp,hr⟩ := mem_filter.mp hu
  obtain ⟨hvB,hvS⟩ := mem_sdiff.mp hv
  let q : B := ⟨v,hvB⟩
  have hpq : H.Adj p q := by
    change G.adjacent X p.val v
    rwa [hp]
  exact hvS (mem_filter.mpr ⟨hvB,q,rfl,hr.trans hpq.reachable⟩)

lemma qConnected_walk {X : Edges G} {u v : Shore G} (p : (quotientGraph G X).Walk u v) :
    G.qConnected X p.support.toFinset := by
  classical
  induction p with
  | @nil a => simpa using qConnected_singleton G X a
  | @cons a b c h p ih =>
    have hb : b ∈ p.support.toFinset := List.mem_toFinset.mpr p.start_mem_support
    have heq : (SimpleGraph.Walk.cons h p).support.toFinset = ({a,b} : Groups G) ∪ p.support.toFinset := by
      ext z
      simp only [SimpleGraph.Walk.support_cons, List.mem_toFinset, List.mem_cons, mem_union, mem_insert,mem_singleton]
      have : z = b → z ∈ p.support := fun hz => hz.symm ▸ p.start_mem_support
      tauto
    rw [heq]
    exact qConnected_union G (qBlockCore_pair G h).2.1 ih ⟨b,mem_inter.mpr ⟨by simp,hb⟩⟩

lemma cycle_block_core {X : Edges G} {u : Shore G} (p : (quotientGraph G X).Walk u u)
    (hp : p.IsCycle) : G.qBlockCore X p.support.toFinset := by
  classical
  refine ⟨?_,qConnected_walk G p,?_⟩
  · have htail := hp.isPath_tail.support_nodup
    have hcard : p.tail.support.toFinset.card = p.tail.support.length := List.toFinset_card_of_nodup htail
    have hsub : p.tail.support.toFinset ⊆ p.support.toFinset := by
      intro w hw
      rw [List.mem_toFinset] at hw ⊢
      rw [← p.cons_support_tail hp.not_nil]
      exact List.mem_cons_of_mem _ hw
    have hle := card_le_card hsub
    rw [hcard, SimpleGraph.Walk.length_support, SimpleGraph.Walk.length_tail] at hle
    have := hp.three_le_length
    omega
  · intro w hw
    have hw' := List.mem_toFinset.mp hw
    let q := p.rotate w hw'
    have hq : q.IsCycle := (SimpleGraph.Walk.isCycle_rotate hw').mpr hp
    have htail : ¬ q.tail.Nil := by
      rw [SimpleGraph.Walk.not_nil_iff_lt_length, SimpleGraph.Walk.length_tail]
      have := hq.three_le_length
      omega
    have hlist : q.support = w :: (q.tail.dropLast.support ++ [w]) := by
      rw [← q.cons_support_tail hq.not_nil, q.tail.support_dropLast_concat htail]
    have hnot : w ∉ q.tail.dropLast.support := by
      have hn := hq.isPath_tail.support_nodup
      rw [← q.tail.support_dropLast_concat htail, List.nodup_append] at hn
      exact fun h => (hn.2.2 w h) w (by simp) rfl
    have heq : p.support.toFinset.erase w = q.tail.dropLast.support.toFinset := by
      ext v
      simp only [mem_erase,List.mem_toFinset]
      rw [← p.mem_support_rotate_iff w hw',hlist,List.mem_cons,List.mem_append,List.mem_singleton]
      exact ⟨fun h => (h.2.resolve_left h.1).resolve_right h.1,
        fun h => ⟨fun he => hnot (he ▸ h),Or.inr (Or.inl h)⟩⟩
    rw [heq]
    exact qConnected_walk G _

lemma exists_quotient_path {X : Edges G} {B : Groups G} (hB : G.qConnected X B)
    {u v : Shore G} (hu : u ∈ B) (hv : v ∈ B) :
    ∃ p : (quotientGraph G X).Walk u v, p.IsPath ∧ ∀ w ∈ p.support, w ∈ B := by
  let H := quotientGraph G X
  let I := H.induce (↑B : Set (Shore G))
  let incl : I →g H := ⟨Subtype.val,fun h => h⟩
  obtain ⟨p,hp⟩ := (induced_preconnected G hB).exists_isPath ⟨u,hu⟩ ⟨v,hv⟩
  refine ⟨p.map incl,hp.map Subtype.val_injective,?_⟩
  intro w hw
  rw [SimpleGraph.Walk.support_map] at hw
  obtain ⟨z,_,rfl⟩ := List.mem_map.mp hw
  exact z.property

lemma cycle_core_through_neighbors {X : Edges G} {Z : Groups G} (hz : G.qConnected X Z)
    {v u w : Shore G} (hv : v ∉ Z) (hu : u ∈ Z) (hw : w ∈ Z) (huw : u ≠ w)
    (hvu : G.adjacent X v u) (hvw : G.adjacent X v w) :
    ∃ C ⊆ insert v Z, G.qBlockCore X C ∧ v ∈ C ∧ u ∈ C ∧ w ∈ C := by
  classical
  let H := quotientGraph G X
  obtain ⟨q,hq,hqZ⟩ := exists_quotient_path G hz hu hw
  have hqv : v ∉ q.support := fun hm => hv (hqZ v hm)
  have hwv : H.Adj w v := adjacent_symm G hvw
  have hvu' : H.Adj v u := hvu
  let c : H.Walk v v := .cons hvu' (q.concat hwv)
  have hc : c.IsCycle := by
    apply SimpleGraph.Walk.isCycle_iff_isPath_tail_and_le_length.mpr
    refine ⟨?_,?_⟩
    · dsimp only [c]
      rw [SimpleGraph.Walk.tail_cons]
      exact (SimpleGraph.Walk.isPath_copy (q.concat hwv) _ _).mpr (hq.concat hqv hwv)
    · have hlen := SimpleGraph.Walk.not_nil_iff_lt_length.mp (fun h : q.Nil => huw h.eq)
      change 3 ≤ (q.concat hwv).length + 1
      rw [SimpleGraph.Walk.length_concat]
      omega
  have hc' : c.support = v :: (q.support ++ [v]) := by
    change v :: (q.concat hwv).support = _
    rw [SimpleGraph.Walk.support_concat]
  refine ⟨c.support.toFinset,?_,cycle_block_core G c hc,?_,?_,?_⟩
  · intro i hi
    simp only [List.mem_toFinset,hc',List.mem_cons,List.mem_append,List.mem_nil_iff,or_false] at hi
    rcases hi with rfl | hi | rfl
    · exact mem_insert_self _ _
    · exact mem_insert_of_mem (hqZ i hi)
    · exact mem_insert_self _ _
  · exact List.mem_toFinset.mpr c.start_mem_support
  · exact List.mem_toFinset.mpr (hc'.symm ▸ List.mem_cons_of_mem _ (List.mem_append_left _ q.start_mem_support))
  · exact List.mem_toFinset.mpr (hc'.symm ▸ List.mem_cons_of_mem _ (List.mem_append_left _ q.end_mem_support))

end WeightedECSS.Graph
