module

public import Solution.Frontier.ExpandedFrontier
public import Solution.Frontier.QuotientRounding
import Solution.Machines.SelectionQueries
import Solution.Ascending.EligibilityEncoding
import Solution.Machines.CountedWords
import Solution.Optimization.RationalQueries
import Mathlib.Tactic

/-! Write the physical frontier quotient from the member masks. Vertices
are routed to their unique member, and the final row holds the virtual edge. -/

public section
noncomputable section
open Finset
set_option autoImplicit false
set_option maxHeartbeats 850000
attribute [local instance] Classical.propDecidable

namespace WeightedECSS.Frontier
open Graph

structure QuotientInput where
  q : QuotientData
  d : Guide q.G
  I : Edges q.G
  hd : ∀ e, 0 ≤ d e
  vertex : V q.G

namespace QuotientInput
variable (a : QuotientInput)

abbrev G := a.q.G
abbrev Q := a.q.graph a.d a.I a.hd

@[expose] def active : Bool := match a.q.exits with
  | .empty _ => false
  | .pair _ _ _ _ _ _ => true

@[expose] def leftExit : V a.G := match a.q.exits with
  | .empty _ => a.vertex
  | .pair e _ _ _ _ _ => insideEnd a.G a.q.C e

@[expose] def rightExit : V a.G := match a.q.exits with
  | .empty _ => a.vertex
  | .pair _ f _ _ _ _ => insideEnd a.G a.q.C f

@[reducible, expose] def rows : Word := wordBatch (List.ofFn fun i : a.q.Id => setWord (a.q.member i))

@[reducible, expose] def routeData : Word :=
  frameWord (List.replicate a.q.members.card true) a.rows

@[reducible, expose] def word : Word :=
  frameWord (graphWord a.G) (frameWord (vectorWord a.d) (frameWord (setWord a.I)
    (frameWord (setWord a.q.C) (frameWord a.routeData (frameWord [a.active]
      (frameWord (List.replicate a.leftExit.val true) (List.replicate a.rightExit.val true)))))))

@[expose] def owner (v : V a.G) : a.q.Id := if v ∈ a.q.C then a.q.route v else a.q.zero

private abbrev RouteJob := (a : QuotientInput) × V a.G

@[reducible] private def routing (x : RouteJob) : Word :=
  frameWord (List.replicate x.2.val true) x.1.routeData

private abbrev OwnerJob := (x : RouteJob) × x.1.q.Id

@[reducible] private def ownerJob (r : OwnerJob) : Word :=
  frameWord (List.replicate r.2.val true) (frameWord (List.replicate r.1.2.val true) r.1.1.rows)

private def inMember : WordQuery ownerJob (fun r => [decide (r.1.2 ∈ r.1.1.q.member r.2)]) :=
  let raw := WordQuery.id ownerJob
  let row : WordQuery ownerJob (fun r => setWord (r.1.1.q.member r.2)) :=
    raw.left.batchLookup (n := fun r : OwnerJob => r.1.1.q.members.card) (i := fun r => r.2)
      (record := fun r i => setWord (r.1.1.q.member i)) raw.right.right
  raw.right.left.maskBit (mask := fun r : OwnerJob => r.1.1.q.member r.2) (i := fun r => r.1.2) row

private lemma not_owner_outside {v : V a.G} (hv : v ∉ a.q.C) (i : a.q.Id) : v ∉ a.q.member i :=
  fun h => hv (a.q.part.inside (a.q.member_mem i) h)

private def routeIndex : WordQuery routing (fun x => natWord (x.1.owner x.2).val) :=
  let raw := WordQuery.id routing
  let basis : WordQuery routing (fun x => frameWord (List.replicate x.1.q.members.card true)
      (frameWord (List.replicate x.2.val true) x.1.rows)) :=
    raw.right.left.pair (raw.left.pair raw.right.right)
  let row := (WordQuery.id ownerJob).left.natValue
  (basis.firstOr (p := fun x j => decide (x.2 ∈ x.1.q.member j))
    (v := fun _ j => natWord j.val) inMember row (WordQuery.const routing (natWord 0))).castOutput fun x => by
    rcases x with ⟨a,v⟩
    change ((List.finRange a.q.members.card).find? fun i => decide (v ∈ a.q.member i)).elim (natWord 0) _ = _
    by_cases hv : v ∈ a.q.C
    · have hHas := a.q.route_mem v hv
      cases h : (List.finRange a.q.members.card).find? (fun i => decide (v ∈ a.q.member i)) with
      | none =>
        exact (List.find?_eq_none.mp h _ (List.mem_finRange _) (decide_eq_true hHas)).elim
      | some i =>
        have hBit := List.find?_some h
        have hi : v ∈ a.q.member i := of_decide_eq_true hBit
        have hI : i = a.q.route v := by
          by_contra hn
          exact disjoint_left.mp (a.q.part.disjoint _ (a.q.member_mem i) _ (a.q.member_mem _)
            (fun he => hn (a.q.member_injective he))) hi hHas
        simp [hI,owner,hv]
    · have h : (List.finRange a.q.members.card).find? (fun i => decide (v ∈ a.q.member i)) = none :=
        List.find?_eq_none.mpr fun i _ h => a.not_owner_outside hv i (of_decide_eq_true h)
      simp [h,owner,hv,QuotientData.zero]

private def routeAt {T : Type} {input : T → Word} {b : T → QuotientInput} {v : (x : T) → V (b x).G}
    (i : WordQuery input (fun x => List.replicate (v x).val true))
    (rows : WordQuery input (fun x => (b x).routeData)) :
    WordQuery input (fun x => natWord ((b x).owner (v x)).val) :=
  (i.pair rows).pipe (routeIndex.reindex fun x => ⟨b x,v x⟩)

private abbrev EdgeJob := (a : QuotientInput) × E a.G

@[reducible] private def edgeJob (x : EdgeJob) : Word := frameWord (List.replicate x.2.val true) x.1.word

private def interBit : WordQuery edgeJob (fun x => [decide (x.2 ∈ x.1.q.inter)]) :=
  let raw := WordQuery.id edgeJob
  let ends := raw.left.endTicks (G := fun x : EdgeJob => x.1.G) (e := fun x => x.2) raw.right.left
  let rest := raw.right.right.right.right
  let c : WordQuery edgeJob (fun x => setWord x.1.q.C) := rest.left
  let s := ends.left.maskBit (i := fun x => (x.1.G.ends x.2).1) c
  let t := ends.right.maskBit (i := fun x => (x.1.G.ends x.2).2) c
  let data : WordQuery edgeJob (fun x => x.1.routeData) := rest.right.left
  let r := routeAt (b := fun x => x.1) (v := fun x => (x.1.G.ends x.2).1) ends.left data
  let w := routeAt (b := fun x => x.1) (v := fun x => (x.1.G.ends x.2).2) ends.right data
  (s.andBit (t.andBit ((r.eqNat w).notBit))).castOutput fun x => by
    simp only [← decide_not,← Bool.decide_and,Fin.val_inj,List.cons.injEq,and_true]
    apply decide_eq_decide.mpr
    rw [inter_iff_route_ne]
    simp only [internal,mem_filter,mem_univ,true_and]
    by_cases h₁ : (x.1.G.ends x.2).1 ∈ x.1.q.C <;> by_cases h₂ : (x.1.G.ends x.2).2 ∈ x.1.q.C <;>
      simp [owner,h₁,h₂]

def interQuery : WordQuery word (fun a => setWord a.q.inter) :=
  let raw := WordQuery.id word
  let m := raw.left.edgeTicks (G := fun a : QuotientInput => a.G)
  ((m.pair raw).writeMask (dataWord := word) (p := fun a e => e ∈ a.q.inter) interBit).castOutput
    (fun a => congrArg setWord (by ext e; simp))

private def physicalRow (x : EdgeJob) : Word :=
  let i := x.1.q.physical x.2
  natWord (x.1.Q.ends i).1.val ++ natWord (x.1.Q.ends i).2.val ++ ratWord (x.1.Q.c i)

private def edgeRow : WordQuery edgeJob physicalRow :=
  let raw := WordQuery.id edgeJob
  let ends := raw.left.endTicks (G := fun x : EdgeJob => x.1.G) (e := fun x => x.2) raw.right.left
  let rest := raw.right.right.right.right
  let data : WordQuery edgeJob (fun x => x.1.routeData) := rest.right.left
  let s := routeAt (b := fun x => x.1) (v := fun x => (x.1.G.ends x.2).1) ends.left data
  let t := routeAt (b := fun x => x.1) (v := fun x => (x.1.G.ends x.2).2) ends.right data
  let z := WordQuery.const edgeJob (ratWord 0)
  let d := raw.left.ratAt (n := fun x => x.1.G.m) (i := fun x => x.2) (values := fun x => x.1.d) raw.right.right.left
  let paid := (raw.left.maskBit (i := fun x => x.2) (mask := fun x => x.1.I) raw.right.right.right.left).notBit
  (interBit.choose (s.append (t.append (paid.choose d z))) (WordQuery.const edgeJob (natWord 0 ++ natWord 0 ++ ratWord 0))).castOutput fun x => by
    have cp := x.1.q.price_physical x.1.d x.1.I x.1.hd x.2
    have he : x.1.Q.ends (x.1.q.physical x.2) = if x.2 ∈ x.1.q.inter then
        (x.1.q.route (x.1.G.ends x.2).1,x.1.q.route (x.1.G.ends x.2).2) else (x.1.q.zero,x.1.q.zero) := by
      change x.1.q.ends (x.1.q.physical x.2) = _
      rw [QuotientData.ends,QuotientData.physical,Fin.addCases_left]
    unfold physicalRow
    dsimp only
    change x.1.q.price x.1.d x.1.I (x.1.q.physical x.2) = _ at cp
    change x.1.q.ends (x.1.q.physical x.2) = _ at he
    rw [cp,he]
    by_cases h : x.2 ∈ x.1.q.inter
    · have hEnds := (mem_filter.mp (mem_filter.mp h).1).2
      by_cases hp : x.2 ∈ x.1.I <;> simp [h,hp,owner,hEnds.1,hEnds.2,List.append_assoc]
    · simp [h,QuotientData.zero]

private def virtualRow (a : QuotientInput) : Word :=
  natWord (a.Q.ends a.q.virtual).1.val ++ natWord (a.Q.ends a.q.virtual).2.val ++ ratWord (a.Q.c a.q.virtual)

private def lastRow : WordQuery word virtualRow :=
  let raw := WordQuery.id word
  let context := raw.right.right.right.right
  let data : WordQuery word (fun a => a.routeData) := context.left
  let s := routeAt (b := id) (v := leftExit) context.right.right.left data
  let t := routeAt (b := id) (v := rightExit) context.right.right.right data
  (context.right.left.choose (s.append t) (WordQuery.const word (natWord 0 ++ natWord 0))).append
    (WordQuery.const word (ratWord 0)) |>.castOutput fun a => by
      have hEnds : a.Q.ends a.q.virtual = a.q.virtEnds := by
        change a.q.ends a.q.virtual = _
        rw [QuotientData.ends,QuotientData.virtual,show Fin.last a.G.m = (0 : Fin 1).natAdd a.G.m from rfl,Fin.addCases_right]
      unfold virtualRow
      rw [a.q.price_virtual a.d a.I a.hd,hEnds]
      cases h : a.q.exits with
      | empty he => simp [active,QuotientData.virtEnds,h,QuotientData.zero,List.append_assoc]
      | pair e f hn he hs ht =>
        have hl := (exit_ends hs).1
        have hr := (exit_ends ht).1
        simp [active,QuotientData.virtEnds,h,leftExit,rightExit,owner,hl,hr,List.append_assoc]

def graphQuery : WordQuery word (fun a => graphWord a.Q) :=
  let raw := WordQuery.id word
  let m := raw.left.edgeTicks (G := QuotientInput.G)
  let n : WordQuery word (fun a => List.replicate a.q.members.card true) := raw.right.right.right.right.left.left
  let physicalRows := (m.pair raw).indexed (dataWord := word) (entry := fun a i => physicalRow ⟨a,i⟩) edgeRow
  (n.append ((WordQuery.const word [false]).append (m.nextTicks.natValue.append (physicalRows.append lastRow)))).castOutput fun a => by
    rw [graphWord,List.ofFn_succ_last,List.flatten_append,List.flatten_cons,List.flatten_nil,List.append_nil]
    have hRows : (fun i : E a.G => natWord (a.Q.ends i.castSucc).1.val ++
      natWord (a.Q.ends i.castSucc).2.val ++ ratWord (a.Q.c i.castSucc)) = fun i => physicalRow ⟨a,i⟩ := rfl
    rw [hRows]
    simp only [virtualRow,QuotientData.virtual,List.append_assoc]

end QuotientInput
end WeightedECSS.Frontier
