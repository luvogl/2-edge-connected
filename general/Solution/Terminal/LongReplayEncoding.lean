module

public import Solution.Ascending.MergerExternal
import Solution.Ascending.EligibilityEncoding
import Solution.Terminal.ReplayActions
import Solution.Graph.Connectivity
import Mathlib.Tactic

/-! Read nonconsecutive deferrals by checking for a connector between the two parts of each fresh label. -/

public section
noncomputable section
open Finset
set_option autoImplicit false
set_option maxHeartbeats 850000
attribute [local instance] Classical.propDecidable

namespace WeightedECSS
open Graph

private theorem parts_of_external {G : Graph} (a : Climb G) {j : ℕ} {C : Shore G} {e : E G}
    (ha : a.valid) (hC : C ∈ a.parts (j+1)) (he : e ∈ a.external j C) :
    let L := a.partAt j (G.ends e).1
    let R := a.partAt j (G.ends e).2
    L ∈ a.kids j C ∧ R ∈ a.kids j C ∧ L ≠ R ∧ e ∈ G.betweenParts L R := by
  obtain ⟨hI,hsep⟩ := (a.mem_external_iff j C e ha hC).mp he
  obtain ⟨_,hL,hR⟩ := mem_filter.mp hI
  have hCover := a.kids_biUnion ha j C hC
  obtain ⟨L,hLK,hUL⟩ := mem_biUnion.mp (hCover.symm ▸ hL)
  obtain ⟨R,hRK,hVR⟩ := mem_biUnion.mp (hCover.symm ▸ hR)
  rw [a.partAt_eq (mem_filter.mp hLK).1 hUL,a.partAt_eq (mem_filter.mp hRK).1 hVR]
  have hn : (G.ends e).2 ∉ L := by simpa only [a.partAt_eq (mem_filter.mp hLK).1 hUL] using hsep
  have hne : L ≠ R := fun h => hn (h.symm ▸ hVR)
  have hn' : (G.ends e).1 ∉ R := fun h => disjoint_left.mp (G.components_disjoint _ L (mem_filter.mp hLK).1 R (mem_filter.mp hRK).1 hne) hUL h
  exact ⟨hLK,hRK,hne,mem_inter.mpr ⟨(G.mem_cut_iff _ _ _).mpr ⟨mem_univ _,fun h => hn (h.mp hUL)⟩,
    (G.mem_cut_iff _ _ _).mpr ⟨mem_univ _,fun h => hn' (h.mpr hVR)⟩⟩⟩

private theorem connector_parts {G : Graph} (a : Climb G) {j : ℕ} {C : Shore G} {e : E G}
    {K : Edges G} (ha : a.valid) (hC : C ∈ a.parts (j+1)) (he : e ∈ a.external j C) :
    (∃ v ∈ a.kids j C, ∃ w ∈ a.kids j C, v ≠ w ∧ e ∈ G.betweenParts v w ∧ (K ∩ G.betweenParts v w).Nonempty) ↔
    (K ∩ G.betweenParts (a.partAt j (G.ends e).1) (a.partAt j (G.ends e).2)).Nonempty := by
  rcases parts_of_external a ha hC he with ⟨hL,hR,hn,hcross⟩
  refine ⟨?_,fun h => ⟨_,hL,_,hR,hn,hcross,h⟩⟩
  rintro ⟨v,hv,w,hw,hne,he,hK⟩
  obtain ⟨hV,hW⟩ := mem_inter.mp he
  have hvcut := ((G.mem_cut_iff _ _ _).mp hV).2
  have hwcut := ((G.mem_cut_iff _ _ _).mp hW).2
  have dis := G.components_disjoint _ v (mem_filter.mp hv).1 w (mem_filter.mp hw).1 hne
  by_cases h : (G.ends e).1 ∈ v
  · have hn' : (G.ends e).1 ∉ w := disjoint_left.mp dis h
    have h' : (G.ends e).2 ∈ w := by by_contra hb; exact hwcut (iff_of_false hn' hb)
    simpa only [a.partAt_eq (mem_filter.mp hv).1 h,a.partAt_eq (mem_filter.mp hw).1 h'] using hK
  · have h' : (G.ends e).2 ∈ v := by by_contra hb; exact hvcut (iff_of_false h hb)
    have hn' : (G.ends e).2 ∉ w := disjoint_left.mp dis h'
    have h'' : (G.ends e).1 ∈ w := by by_contra hb; exact hwcut (iff_of_false hb hn')
    simpa only [a.partAt_eq (mem_filter.mp hv).1 h',a.partAt_eq (mem_filter.mp hw).1 h'',Graph.betweenParts,inter_comm (G.cut univ w) (G.cut univ v)] using hK

private structure LongData where
  G : Graph
  a : Climb G
  j : ℕ
  C : Shore G
  K : Edges G
  D : Edges G
  valid : a.valid
  parent : C ∈ a.parts (j+1)
  exterior : D ⊆ a.external j C

private def LongData.word (x : LongData) : Word :=
  frameWord (graphWord x.G) (frameWord (x.a.bandRow x.j) (frameWord (setWord x.K) (setWord x.D)))

private abbrev LongEdge := (x : LongData) × E x.G

private def longEdgeWord (e : LongEdge) : Word := frameWord (List.replicate e.2.val true) e.1.word

private def noConnector : WordQuery longEdgeWord (fun e => [decide (e.2 ∈ e.1.a.longLabels e.1.j e.1.C e.1.K e.1.D)]) :=
  let raw := WordQuery.id longEdgeWord
  let graph := raw.right.left
  let row := raw.right.right.left
  let endpoints := raw.left.endTicks (G := fun e : LongEdge => e.1.G) (e := fun e : LongEdge => e.2) graph
  let childL := row.bandPartAt (v := fun e : LongEdge => (e.1.G.ends e.2).1) endpoints.left
  let childR := row.bandPartAt (v := fun e : LongEdge => (e.1.G.ends e.2).2) endpoints.right
  let K := raw.right.right.right.left
  let Kleft := graph.cutMask (G := fun e : LongEdge => e.1.G) K childL
  let Kright := graph.cutMask (G := fun e : LongEdge => e.1.G) K childR
  let both := Kleft.interMask Kright
  let absent := both.maskCard.eqNat (WordQuery.const longEdgeWord (natWord 0))
  ((raw.left.maskBit (i := fun e : LongEdge => e.2) raw.right.right.right.right).andBit absent).castOutput fun e => by
    simp only [← Bool.decide_and,Climb.longLabels,mem_filter]
    congr 1
    apply decide_eq_decide.mpr
    by_cases hD : e.2 ∈ e.1.D
    · have hEq : e.1.G.cut e.1.K (e.1.a.partAt e.1.j (e.1.G.ends e.2).1) ∩ e.1.G.cut e.1.K (e.1.a.partAt e.1.j (e.1.G.ends e.2).2) =
          e.1.K ∩ e.1.G.betweenParts (e.1.a.partAt e.1.j (e.1.G.ends e.2).1) (e.1.a.partAt e.1.j (e.1.G.ends e.2).2) := by
        ext f
        simp only [Graph.betweenParts,mem_inter,Graph.mem_cut_iff,mem_univ,true_and]
        tauto
      simp only [hD,true_and,hEq,card_eq_zero,← not_nonempty_iff_eq_empty,connector_parts e.1.a e.1.valid e.1.parent (e.1.exterior hD)]
    · simp [hD]

private def longQuery : WordQuery LongData.word (fun x => setWord (x.a.longLabels x.j x.C x.K x.D)) :=
  let raw := WordQuery.id LongData.word
  ((raw.left.edgeTicks (G := LongData.G)).pair raw).writeMask (dataWord := LongData.word)
    (p := fun x (e : E x.G) => e ∈ x.a.longLabels x.j x.C x.K x.D) noConnector |>.castOutput fun x => by congr 1; ext e; simp

def Machine.longDeferrals : Machine := longQuery.machine

theorem Machine.runs_longDeferrals {G : Graph} (a : Climb G) (j : ℕ) (C : Shore G) (K D : Edges G)
    (ha : a.valid) (hC : C ∈ a.parts (j+1)) (hD : D ⊆ a.external j C) :
    Machine.longDeferrals.runs (frameWord (graphWord G) (frameWord (a.bandRow j) (frameWord (setWord K) (setWord D))))
      (setWord (a.longLabels j C K D)) := longQuery.runs ⟨G,a,j,C,K,D,ha,hC,hD⟩

end WeightedECSS
