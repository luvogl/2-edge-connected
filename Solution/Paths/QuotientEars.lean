module

public import Solution.Paths.QuotientCycles
import Solution.Paths.QuotientBlocks
import Mathlib.Combinatorics.SimpleGraph.Paths

/-! A proper subset of a quotient block has a path joining two of its vertices through the complement. -/

public section
noncomputable section
open Finset
set_option autoImplicit false

namespace BoundedWeights.Graph

variable (G : Graph)

private lemma exists_two_attachments {X : Edges G} {B S Z : Groups G}
    (hB : G.qBlockCore X B) (hSB : S ⊆ B) (hS : 2 ≤ S.card) (hZ : Z ⊆ B \ S)
    (hZn : Z.Nonempty)
    (hclosed : ∀ z ∈ Z, ∀ w ∈ B \ S, G.adjacent X z w → w ∈ Z) :
    ∃ a ∈ S, ∃ b ∈ S, a ≠ b ∧ (∃ u ∈ Z, G.adjacent X a u) ∧ (∃ v ∈ Z, G.adjacent X v b) := by
  classical
  obtain ⟨z,hz⟩ := hZn
  obtain ⟨s,hs⟩ := card_pos.mp (show 0 < S.card by omega)
  have hsZ : s ∉ Z := fun h => (mem_sdiff.mp (hZ h)).2 hs
  have hzB := (mem_sdiff.mp (hZ hz)).1
  obtain ⟨u,huB,a,haB,huZ,haZ,hua⟩ :=
    qConnected_crossing G hB.2.1 Z ⟨z,hzB,hz⟩ ⟨s,hSB hs,hsZ⟩
  have haS : a ∈ S := by
    by_contra hn
    exact haZ (hclosed u huZ a (mem_sdiff.mpr ⟨haB,hn⟩) hua)
  have hSne : (S.erase a).Nonempty := card_pos.mp (by rw [card_erase_of_mem haS]; omega)
  obtain ⟨t,ht⟩ := hSne
  have hzA : z ∈ B.erase a := mem_erase.mpr ⟨fun h => haZ (h ▸ hz),hzB⟩
  have htA : t ∈ B.erase a := mem_erase.mpr ⟨(mem_erase.mp ht).1,hSB (mem_of_mem_erase ht)⟩
  have htZ : t ∉ Z := fun h => (mem_sdiff.mp (hZ h)).2 (mem_of_mem_erase ht)
  obtain ⟨v,_,b,hbA,hvZ,hbZ,hvb⟩ :=
    qConnected_crossing G (hB.2.2 a haB) Z ⟨z,hzA,hz⟩ ⟨t,htA,htZ⟩
  have hbS : b ∈ S := by
    by_contra hn
    exact hbZ (hclosed v hvZ b (mem_sdiff.mpr ⟨mem_of_mem_erase hbA,hn⟩) hvb)
  exact ⟨a,haS,b,hbS,(mem_erase.mp hbA).1.symm,⟨u,huZ,adjacent_symm G hua⟩,⟨v,hvZ,hvb⟩⟩

lemma quotient_ear_of_attachments {X : Edges G} {S Z : Groups G} (hconn : G.qConnected X Z)
    (hZS : Disjoint Z S) {a b u v : Shore G} (ha : a ∈ S) (hb : b ∈ S) (hab : a ≠ b)
    (hu : u ∈ Z) (hv : v ∈ Z) (hau : G.adjacent X a u) (hvb : G.adjacent X v b) :
    ∃ p : (G.quotientGraph X).Walk a b, p.IsPath ∧ 1 < p.length ∧
      (∀ w ∈ p.support, w ∈ S ∪ Z) ∧ p.support.toFinset ∩ S = {a,b} := by
  classical
  obtain ⟨p,hp,hpZ⟩ := exists_quotient_path G hconn hu hv
  have hpS : ∀ w ∈ p.support, w ∉ S := fun w hw => disjoint_left.mp hZS (hpZ w hw)
  let q := p.concat (show (G.quotientGraph X).Adj v b from hvb)
  let e : (G.quotientGraph X).Walk a b := .cons hau q
  have hlist : e.support = a :: (p.support ++ [b]) := by
    change a :: (p.concat (show (G.quotientGraph X).Adj v b from hvb)).support = _
    rw [SimpleGraph.Walk.support_concat]
  have hpath : e.IsPath := by
    rw [SimpleGraph.Walk.isPath_def, hlist, List.nodup_cons, List.nodup_append]
    refine ⟨?_, hp.support_nodup, by simp, ?_⟩
    · simp only [List.mem_append, List.mem_singleton, not_or]
      exact ⟨fun h => hpS a h ha,hab⟩
    · intro w hw w' hw' heq
      have hb' := List.mem_singleton.mp hw'
      exact hpS w hw ((heq.trans hb').symm ▸ hb)
  refine ⟨e,hpath,?_,?_,?_⟩
  · change 1 < (p.concat (show (G.quotientGraph X).Adj v b from hvb)).length + 1
    rw [SimpleGraph.Walk.length_concat]
    omega
  · intro w hw
    simp only [hlist,List.mem_cons,List.mem_append,List.mem_nil_iff,or_false] at hw
    rcases hw with rfl | hw | rfl
    · exact mem_union_left _ ha
    · exact mem_union_right _ (hpZ w hw)
    · exact mem_union_left _ hb
  · ext w
    simp only [mem_inter,List.mem_toFinset,hlist,List.mem_cons,List.mem_append,
      List.mem_nil_iff,or_false,mem_insert,mem_singleton]
    constructor
    · rintro ⟨rfl | hw | rfl,hs⟩
      · exact Or.inl rfl
      · exact (hpS w hw hs).elim
      · exact Or.inr rfl
    · rintro (rfl | rfl)
      · exact ⟨Or.inl rfl,ha⟩
      · exact ⟨Or.inr (Or.inr rfl),hb⟩

theorem exists_quotient_ear {X : Edges G} {B S : Groups G} (hB : G.qBlockCore X B)
    (hSB : S ⊂ B) (hS : 2 ≤ S.card) :
    ∃ a ∈ S, ∃ b ∈ S, a ≠ b ∧
      ∃ p : (G.quotientGraph X).Walk a b, p.IsPath ∧ 1 < p.length ∧
        (∀ w ∈ p.support, w ∈ B) ∧ p.support.toFinset ∩ S = {a,b} := by
  classical
  obtain ⟨z,hz⟩ := exists_of_ssubset hSB
  obtain ⟨Z,hZ,hzZ,hconn,hclosed⟩ := exists_closed_qConnected G (X := X)
    (show z ∈ B \ S from mem_sdiff.mpr hz)
  obtain ⟨a,ha,b,hb,hab,⟨u,hu,hau⟩,⟨v,hv,hvb⟩⟩ :=
    exists_two_attachments G hB hSB.subset hS hZ ⟨z,hzZ⟩ hclosed
  have hdisj : Disjoint Z S := disjoint_left.mpr fun _ hz => (mem_sdiff.mp (hZ hz)).2
  obtain ⟨p,hp,hlen,hU,hI⟩ := quotient_ear_of_attachments G hconn hdisj ha hb hab hu hv hau hvb
  exact ⟨a,ha,b,hb,hab,p,hp,hlen,fun w hw => (mem_union.mp (hU w hw)).elim
    (fun h => hSB.subset h) (fun h => (mem_sdiff.mp (hZ h)).1),hI⟩

end BoundedWeights.Graph
