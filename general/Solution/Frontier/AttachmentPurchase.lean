module

public import Solution.Frontier.AttachmentEncoding
import Solution.Graph.QueryOperations
import Solution.Machines.CountedWords
import Solution.Machines.Composition
import Solution.Machines.FrameOperations
import Solution.Machines.WordTransforms
import Mathlib.Tactic

/-! Read back the physical labels from the rooted vertex-deletion repair. -/

public section
noncomputable section
open Finset
set_option autoImplicit false
set_option maxHeartbeats 850000
attribute [local instance] Classical.propDecidable

namespace WeightedECSS.Frontier
open Graph

private structure ArcAnswer where
  a : AttachmentInput
  p : Fin ((a.G.m+a.G.m)+a.G.n*a.G.n) → ℚ

private def ArcAnswer.mask (r : ArcAnswer) : Word := List.ofFn fun i => decide (0 < r.p i)
private def ArcAnswer.word (r : ArcAnswer) : Word := frameWord r.a.word r.mask

private def labelsByOrientation (r : ArcAnswer) (b : Bool) : Edges r.a.G :=
  univ.filter fun e => 0 < r.p ((attachmentIndex r.a.G).symm (.inl (e,b)))

private lemma mask_orientation (r : ArcAnswer) : r.mask =
    setWord (labelsByOrientation r false) ++ (setWord (labelsByOrientation r true) ++
      List.ofFn fun i : Fin (r.a.G.n*r.a.G.n) => decide (0 < r.p (i.natAdd (r.a.G.m+r.a.G.m)))) := by
  have h (e : E r.a.G) :
      (attachmentIndex r.a.G).symm (.inl (e,false)) = (e.castAdd r.a.G.m).castAdd (r.a.G.n*r.a.G.n) ∧
      (attachmentIndex r.a.G).symm (.inl (e,true)) = (e.natAdd r.a.G.m).castAdd (r.a.G.n*r.a.G.n) := by
    have hi (j : Fin (r.a.G.m+r.a.G.m)) : attachmentIndex r.a.G (j.castAdd (r.a.G.n*r.a.G.n)) =
        .inl (r.a.G.bidirectedArc j) := by
      simp [attachmentIndex,Equiv.trans_apply,finSumFinEquiv_symm_apply_castAdd]
    constructor <;> apply (attachmentIndex r.a.G).symm_apply_eq.mpr <;>
      simp only [hi,Graph.bidirectedArc_castAdd,Graph.bidirectedArc_natAdd]
  simp only [ArcAnswer.mask,setWord]
  rw [← List.append_assoc,← List.ofFn_fin_append,← List.ofFn_fin_append]
  congr 1
  funext i
  refine Fin.addCases ?_ ?_ i
  · intro j
    rw [Fin.append_left]
    refine Fin.addCases ?_ ?_ j
    · intro e
      rw [Fin.append_left]
      simp only [labelsByOrientation,setWord,mem_filter,mem_univ,true_and,(h e).1]
    · intro e
      rw [Fin.append_right]
      simp only [labelsByOrientation,setWord,mem_filter,mem_univ,true_and,(h e).2]
  · intro j
    rw [Fin.append_right]

private def readOrientations : WordQuery ArcAnswer.word (fun r => setWord (attachmentPurchased r.p)) :=
  let raw := WordQuery.id ArcAnswer.word
  let width := raw.left.left.left.edgeTicks (G := fun r : ArcAnswer => r.a.G)
  let splitArg := width.pair raw.right
  let left : WordQuery ArcAnswer.word (fun r => setWord (labelsByOrientation r false)) :=
    splitArg.mapOutput Machine.takeCountedPrefix fun r => by
      have h := Machine.runs_takeCountedPrefix (setWord (labelsByOrientation r false))
        (setWord (labelsByOrientation r true) ++ List.ofFn fun i : Fin (r.a.G.n*r.a.G.n) =>
          decide (0 < r.p (i.natAdd (r.a.G.m+r.a.G.m))))
      rw [← mask_orientation] at h
      simpa only [setWord,List.length_ofFn] using h
  let rest : WordQuery ArcAnswer.word (fun r => setWord (labelsByOrientation r true) ++
      List.ofFn fun i : Fin (r.a.G.n*r.a.G.n) => decide (0 < r.p (i.natAdd (r.a.G.m+r.a.G.m)))) :=
    splitArg.mapOutput Machine.dropCountedPrefix fun r => by
      have h := Machine.runs_dropCountedPrefix (setWord (labelsByOrientation r false))
        (setWord (labelsByOrientation r true) ++ List.ofFn fun i : Fin (r.a.G.n*r.a.G.n) =>
          decide (0 < r.p (i.natAdd (r.a.G.m+r.a.G.m))))
      rw [← mask_orientation] at h
      simpa only [setWord,List.length_ofFn] using h
  let right := (width.pair rest).mapOutput Machine.takeCountedPrefix (fun r => by
    simpa only [setWord,List.length_ofFn] using
      Machine.runs_takeCountedPrefix (setWord (labelsByOrientation r true))
        (List.ofFn fun i : Fin (r.a.G.n*r.a.G.n) => decide (0 < r.p (i.natAdd (r.a.G.m+r.a.G.m)))))
  (left.unionMask (B := fun r => labelsByOrientation r true) right).castOutput fun r => by
    congr 1
    ext e
    simp only [mem_union,labelsByOrientation,attachmentPurchased,mem_filter,mem_univ,true_and,Bool.exists_bool]

def MachineAttachment : Machine :=
  (Machine.identityWord.pairOutput (attachmentRequest.machine.compose Machine.minimumRootedPurchase)).compose readOrientations.machine

theorem attachment_purchase (a : AttachmentInput) (x : Guide a.G) (hx : ∀ e, 0 ≤ x e ∧ x e ≤ 1)
    (hw : ∀ e, 0 ≤ a.price e)
    (hCut : ∀ v ∈ a.terminals, v ≠ a.tree.root → ∀ S : Shore a.G, S.Nonempty → a.tree.root ∉ S → v ∉ S →
      (1 : ℚ) ≤ ∑ e ∈ deleteCut a.G univ v S, x e) :
    ∃ B, MachineAttachment.runs a.word (setWord B) ∧
      a.G.cost a.price B ≤ 2*(∑ e, a.price e*x e) ∧
      ∀ v ∈ a.terminals, v ≠ a.tree.root → ∀ S : Shore a.G, S.Nonempty → a.tree.root ∉ S → v ∉ S →
        (deleteCut a.G (a.tree.bought ∪ B) v S).Nonempty := by
  let f := attachmentCapacity a.tree.order a.terminals x ∘ attachmentIndex a.G
  have hF : a.net.feasible f := attachment_network_feasible a.tree.order a.terminals a.price x hx hCut
  obtain ⟨p,hp,hB,hMin,hRun⟩ := Machine.runs_minimumRootedPurchase a.net ⟨f,hF⟩
  let answer : ArcAnswer := ⟨a,p⟩
  have hStart := Machine.runs_compose _ _ _ _ _ (attachmentRequest.runs a) hRun
  have hOut : MachineAttachment.runs a.word (setWord (attachmentPurchased p)) :=
    Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ _ _ _ (Machine.runs_identityWord a.word) hStart)
      (readOrientations.runs answer)
  exact ⟨attachmentPurchased p,hOut,attachment_spend a.tree.order a.terminals a.price x hw p hp hB (hMin f hF),
    fun v hv hvr S hS hR hV => attachment_repairs a.tree.bought a.tree.isTree a.tree.root a.terminals a.price hp v hv hvr S hS hR hV⟩

end WeightedECSS.Frontier
