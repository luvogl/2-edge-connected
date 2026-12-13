module

public import Solution.Terminal.PaddedGadget
public import Solution.Terminal.TrimEncoding
import all Solution.Terminal.TrimEncoding
import all Solution.Terminal.ProfileEncoding
import Solution.Graph.DegreeEncoding
import Solution.Machines.BatchLength
import Solution.Machines.Composition
import Solution.Machines.Conditional
import Solution.Machines.GraphHeader
import Solution.Machines.QueryFields
import Solution.Machines.RecordProducts
import Solution.Machines.WordTransforms
import Mathlib.Tactic

/-! Locate the terminal block containing an endpoint in the ordered profile table. -/

public section
noncomputable section
set_option autoImplicit false
open Finset
open WeightedECSS.Graph
attribute [local instance] Classical.propDecidable

namespace WeightedECSS

private structure PaddedInput where
  args : ProfileInput
  valid : args.G.terminalOK args.T
  y : Guide args.G

private def PaddedInput.word (a : PaddedInput) : Word :=
  frameWord a.args.shared (frameWord (profileTable a.args) (vectorWord a.y))

private abbrev PaddedEdge := (a : PaddedInput) × E a.args.G

private def paddedEdgeWord (b : PaddedEdge) : Word :=
  frameWord (List.replicate b.2.val true) b.1.word

private def paddedEdgeEndpoints :
    WordQuery paddedEdgeWord (fun b => frameWord (List.replicate (b.1.args.G.ends b.2).1.val true)
      (List.replicate (b.1.args.G.ends b.2).2.val true)) :=
  let raw := WordQuery.id paddedEdgeWord
  (raw.left.pair raw.right.left.left).mapOutput Machine.edgeEndpointsAt
    (fun b => Machine.runs_edgeEndpointsAt b.1.args.G b.2)

private def paddedEdgeSelected : WordQuery paddedEdgeWord (fun b => [decide (b.2 ∈ b.1.args.T.labels)]) :=
  let raw := WordQuery.id paddedEdgeWord
  raw.left.maskBit raw.right.left.right.right

private structure PortCheck where
  a : ProfileInput
  vertex : V a.G
  block : Shore a.G

private def portCheckWord (b : PortCheck) : Word :=
  frameWord (terminalProfileWord b.a b.block) (List.replicate b.vertex.val true)

private def portCheck : WordQuery portCheckWord (fun b => [decide (b.vertex ∉ b.block)]) :=
  let raw := WordQuery.id portCheckWord
  ((raw.right.maskBit raw.left.left).notBit).castOutput fun a => by
    exact congrArg (fun b => [b]) (by simp)

private theorem list_flag_first {A : Type} [DecidableEq A] {l : List A} {v : A} (h : v ∈ l) :
    ∃ tail, l.map (fun x => decide (x ≠ v)) =
      List.replicate (l.idxOf v) true ++ (false :: tail) := by
  induction l with
  | nil => simp at h
  | cons a xs ih =>
    by_cases he : a = v
    · subst a
      exact ⟨xs.map (fun x => decide (x ≠ v)),by simp only [List.map_cons,ne_eq,not_true_eq_false,decide_false,
        List.idxOf_cons_self,List.replicate_zero,List.nil_append]⟩
    · have hm : v ∈ xs := (List.mem_cons.mp h).resolve_left (Ne.symm he)
      obtain ⟨tail,ht⟩ := ih hm
      have hIndex : (a::xs).idxOf v = xs.idxOf v+1 := by simp [List.idxOf_cons,he,Ne.symm he]
      exact ⟨tail,by simp only [hIndex,List.map_cons,decide_eq_true he,ht,List.replicate_succ,List.cons_append]⟩

private abbrev SelectedPaddedEdge := {b : PaddedEdge // b.2 ∈ b.1.args.T.labels}

private def padEndpoint (b : PaddedEdge) (side : Bool) : V b.1.args.G :=
  if side then (b.1.args.G.ends b.2).2 else (b.1.args.G.ends b.2).1

private def paddedEndpoint (side : Bool) :
    WordQuery paddedEdgeWord (fun b => List.replicate (padEndpoint b side).val true) :=
  match side with
  | false => paddedEdgeEndpoints.left
  | true => paddedEdgeEndpoints.right

private def portFlags (side : Bool) : WordQuery paddedEdgeWord (fun b =>
    (b.1.args.G.orderedTerminals b.1.args.T).map (fun v => decide (padEndpoint b side ∉ v))) :=
  let raw := WordQuery.id paddedEdgeWord
  ((paddedEndpoint side).pair raw.right.right.left).mapOutput (Machine.mapSharedRecords portCheck.machine) fun b => by
    have h := Machine.runs_mapSharedRecords portCheck.machine (List.replicate (padEndpoint b side).val true)
      (b.1.args.G.orderedTerminals b.1.args.T) (terminalProfileWord b.1.args)
      (fun v => [decide (padEndpoint b side ∉ v)]) (fun v _ => portCheck.runs ⟨b.1.args,padEndpoint b side,v⟩)
    simpa only [profileTable,← List.map_eq_flatMap] using h

private def selectedPortIndex (side : Bool) : WordQuery (paddedEdgeWord ∘ (Subtype.val : SelectedPaddedEdge → PaddedEdge))
    (fun b => List.replicate (paddedPortIndex b.1.1.args.T b.1.1.valid b.1.2 side).val true) :=
  ((portFlags side).reindex Subtype.val).mapOutput Machine.takeUnaryPrefix fun b => by
    let a := b.val.1
    let e := b.val.2
    let v := a.args.G.terminalPort a.args.T a.valid ⟨e,b.property⟩ side
    let xs := a.args.G.orderedTerminals a.args.T
    have hv : v.val ∈ xs := (a.args.G.orderedTerminals_mem a.args.T v.val).mpr v.property
    obtain ⟨tail,hTail⟩ := list_flag_first hv
    have hEq : xs.map (fun u => decide (padEndpoint b.val side ∉ u)) = xs.map (fun u => decide (u ≠ v.val)) := by
      apply List.map_congr_left
      intro u hu
      let g : TerminalBlock a.args.T := ⟨u,(a.args.G.orderedTerminals_mem a.args.T u).mp hu⟩
      have h := terminal_port_eq a.args.T a.valid ⟨e,b.property⟩ side g
      apply decide_eq_decide.mpr
      change ¬ (a.args.G.terminalEndpoint a.args.T ⟨e,b.property⟩ side ∈ (g : Shore a.args.G)) ↔ u ≠ v.val
      rw [← h]
      exact not_congr ⟨fun hh => (congrArg Subtype.val hh).symm,fun hh => Subtype.ext hh.symm⟩
    change Machine.takeUnaryPrefix.runs (xs.map (fun u => decide (padEndpoint b.val side ∉ u))) _
    rw [hEq,hTail]
    simpa only [paddedPortIndex,b.property,dite_true,Fin.val_castSucc,terminalBlockIndex,v,e,a,xs] using
      Machine.runs_takeUnaryPrefix (xs.idxOf v.val) tail

private def paddedTerminalCount :
    WordQuery paddedEdgeWord (fun b => List.replicate (b.1.args.G.orderedTerminals b.1.args.T).length true) :=
  ((WordQuery.id paddedEdgeWord).right.right.left).mapOutput Machine.batchUnaryLength fun b => by
    simpa only [profileTable,List.length_map] using
      Machine.runs_batchUnaryLength ((b.1.args.G.orderedTerminals b.1.args.T).map (terminalProfileWord b.1.args))

private def paddedPortTicks (side : Bool) : WordQuery paddedEdgeWord
    (fun b => List.replicate (paddedPortIndex b.1.args.T b.1.valid b.2 side).val true) :=
  let chosen := selectedPortIndex side
  ⟨paddedEdgeSelected.machine.chooseQuery chosen.machine paddedTerminalCount.machine,fun b =>
    Machine.runs_chooseQuery _ _ _ (paddedEdgeSelected.runs b)
      (fun h => chosen.runs ⟨b,of_decide_eq_true h⟩)
      (fun h => by simpa only [paddedPortIndex,of_decide_eq_false h,dite_false,Fin.val_last] using paddedTerminalCount.runs b)⟩

end WeightedECSS
