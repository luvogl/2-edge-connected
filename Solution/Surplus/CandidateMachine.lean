module

public import Solution.Machines.FamilyEncoding
public import Solution.Optimization.RationalQueries
import Solution.Graph.ExteriorEncoding
import Solution.Machines.GraphHeader
import Solution.Machines.GraphRows
import Solution.Machines.GraphValues
import Solution.Machines.WordTransforms

/-! Build both purchases from a backup table and compare their true prices. -/

public section
noncomputable section
open Finset
set_option autoImplicit false

namespace BoundedWeights

open Graph

structure SurplusCandidates where
  G : Graph
  T : Edges G
  J : Edges G
  backup : E G → E G

namespace SurplusCandidates

@[expose] def records (a : SurplusCandidates) : Word :=
  wordBatch (List.ofFn fun f => setWord ({a.backup f} : Edges a.G))

@[expose] def word (a : SurplusCandidates) : Word :=
  frameWord (graphWord a.G) (frameWord (setWord a.T) (frameWord (setWord a.J) a.records))

@[expose] def first (a : SurplusCandidates) : Edges a.G := a.T ∪ a.T.image a.backup
@[expose] def second (a : SurplusCandidates) : Edges a.G := a.T ∪ (a.J \ a.T) ∪ (a.J ∩ a.T).image a.backup

@[expose] def better (a : SurplusCandidates) : Edges a.G :=
  if a.G.price a.first < a.G.price a.second then a.first else a.second

lemma better_spec (a : SurplusCandidates) (h₁ : a.G.feasible a.first) (h₂ : a.G.feasible a.second) :
    a.G.feasible a.better ∧ a.G.price a.better ≤ a.G.price a.first ∧ a.G.price a.better ≤ a.G.price a.second := by
  unfold better
  split
  · exact ⟨h₁,le_rfl,(by assumption : a.G.price a.first < a.G.price a.second).le⟩
  · exact ⟨h₂,le_of_not_gt (by assumption : ¬ a.G.price a.first < a.G.price a.second),le_rfl⟩

private def width : WordQuery word (fun a => List.replicate a.G.m true) :=
  (WordQuery.id word).left.mapOutput Machine.edgeCount fun a => by
    simpa only [List.append_nil] using Machine.runs_edgeCount a.G []

private abbrev Transfer := (a : SurplusCandidates) × Edges a.G

private def transferData (x : Transfer) : Word :=
  frameWord (List.replicate x.1.G.m true) (frameWord (setWord x.2) x.1.records)

private def transferJob (x : (a : Transfer) × E a.1.G) : Word :=
  frameWord (List.replicate x.2.val true) (transferData x.1)

private def selectedBackup (x : Transfer) (f : E x.1.G) : Edges x.1.G :=
  if f ∈ x.2 then {x.1.backup f} else ∅

private def oneBackup : WordQuery transferJob (fun x => setWord (selectedBackup x.1 x.2)) :=
  let f := WordQuery.id transferJob
  let picked := f.left.batchLookup (record := fun (x : (a : Transfer) × E a.1.G) j =>
    setWord ({x.1.1.backup j} : Edges x.1.1.G)) f.right.right.right
  let empty : WordQuery transferJob (fun x => setWord (∅ : Edges x.1.1.G)) :=
    f.right.left.mapOutput (Machine.mapWord (fun _ => [false]) []) fun x => by
      simpa only [← List.map_eq_flatMap,List.map_replicate,List.append_nil,setWord,notMem_empty,decide_false,List.ofFn_const]
        using Machine.runs_mapWord (fun _ => [false]) [] (List.replicate x.1.1.G.m true)
  ((f.left.maskBit f.right.right.left).choose picked empty).castOutput fun x => by
    by_cases h : x.2 ∈ x.1.2 <;> simp [selectedBackup,h]

private def imageBackups : WordQuery transferData (fun x => setWord (x.2.image x.1.backup)) :=
  let f := WordQuery.id transferData
  let w := WordQuery.indexedFramed (n := fun x : Transfer => x.1.G.m) (dataWord := transferData)
    (entry := fun x e => setWord (selectedBackup x e)) (f.left.pair f) oneBackup
  (f.left.pair w).mapOutput Machine.unionMasks fun x => by
    let xs := List.ofFn (selectedBackup x)
    have h := Machine.runs_unionMasks xs
    rw [List.map_ofFn] at h
    have hImage : xs.toFinset.biUnion id = x.2.image x.1.backup := by
      ext e
      simp only [mem_biUnion,List.mem_toFinset,mem_image,id_eq,xs,List.mem_ofFn]
      constructor
      · rintro ⟨S,⟨i,rfl⟩,he⟩
        by_cases hi : i ∈ x.2
        · exact ⟨i,hi,(mem_singleton.mp (by simpa only [selectedBackup,ite_eq_left hi] using he)).symm⟩
        · simp only [selectedBackup,ite_eq_right hi,notMem_empty] at he
      · rintro ⟨i,hi,rfl⟩
        exact ⟨_,⟨i,rfl⟩,by simp only [selectedBackup,ite_eq_left hi,mem_singleton]⟩
    rw [hImage] at h
    exact h

private def backupImage {S : (a : SurplusCandidates) → Edges a.G}
    (mask : WordQuery word (fun a => setWord (S a))) : WordQuery word (fun a => setWord ((S a).image a.backup)) :=
  let f := WordQuery.id word
  (width.pair (mask.pair f.right.right.right)).pipe (imageBackups.reindex (fun a => (⟨a,S a⟩ : Transfer)))

private def firstQuery : WordQuery word (fun a => setWord a.first) :=
  let T := (WordQuery.id word).right.left
  T.unionMask (backupImage T)

private def secondQuery : WordQuery word (fun a => setWord a.second) :=
  let T := (WordQuery.id word).right.left
  let J := (WordQuery.id word).right.right.left
  (T.unionMask (J.subtractMask T)).unionMask (backupImage (J.intersectMask T))

def betterQuery : WordQuery word (fun a => setWord a.better) :=
  let prices : WordQuery word (fun a => vectorWord a.G.c) :=
    (WordQuery.id word).left.mapOutput Machine.graphPriceVector fun a => by
      simpa only [List.append_nil] using Machine.runs_graphPriceVector a.G []
  let p := firstQuery.sumOn prices
  let q := secondQuery.sumOn prices
  ((p.lessRat q).choose firstQuery secondQuery).castOutput fun a => by
    change (if decide (a.G.price a.first < a.G.price a.second) then setWord a.first else setWord a.second) = setWord a.better
    by_cases h : a.G.price a.first < a.G.price a.second
    · simp only [better,h,ite_true,decide_true]
    · simp only [better,h,ite_false,decide_false,Bool.false_eq_true]

end SurplusCandidates
end BoundedWeights
