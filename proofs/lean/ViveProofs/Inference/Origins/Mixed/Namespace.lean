-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Origins.Mixed.Imports

/-! The value and frame procedures of one source unit claim disjoint names during parsing. -/
namespace ViveProofs.Inference.Origins.Mixed

open Vive.Surface Vive.Surface.Elaboration
open ViveProofs.Parser (Reads reads_bind)
open ViveProofs.Effects.Generation (Relates)

open ViveProofs.Parser
open Vive.Surface.Parser (placeName?)

private theorem unmarked {s : String} (valid : Grammar.Lexical.Name s h) : '<' ∉ s.toList := by
  have bad : ¬Grammar.Lexical.Subsequent '<' h := by
    unfold Grammar.Lexical.Subsequent Grammar.Lexical.Initial
    cases h <;> decide
  unfold Grammar.Lexical.Name at valid
  cases eq : s.toList <;> rw [eq] at valid
  · contradiction
  · simp only [List.mem_cons,not_or]
    exact ⟨fun eq => bad (.inl (eq.symm ▸ valid.1)),fun mem => bad (valid.2 _ mem)⟩

private theorem claimed {d : Vive.Source.Declaration} (val : d.procedure = some p) (plain : Grammar.Lexical.Name p.name) :
    placeName? d = some p.name := by
  have one : p.name.splitOn "<" = [p.name] := (ViveProofs.Text.splitOn_one _ '<').mpr ⟨rfl,unmarked plain⟩
  simp [placeName?,val,Vive.Source.Targets.name,one,List.head!]

def Apart (values : Array Decl) (pending : Frame.Pending) :=
  ∀ d ∈ pending.unit.declarations, ∀ p, d.procedure = some p → Grammar.Lexical.Name p.name →
    p.name ∉ Declarations.declaredNames values.toList

private theorem defined (read : Modules.Defined file path_ role mixed init s ds final_ t) (start : NoWorker init) :
    Apart ds final_ := by
  obtain ⟨_,_,eq,rfl,distinct⟩ := read
  intro d mem p val plain name
  have loc := Array.mem_toList.mpr mem
  rw [ViveProofs.Parser.Frames.Entries.added] at loc
  rcases List.mem_append.mp loc with before_|here
  · rw [start d (Array.mem_toList.mp before_)] at val
    cases val
  · obtain ⟨e,member,rfl⟩ := List.mem_map.mp here
    rw [←eq] at name
    exact (List.pairwise_append.mp distinct.both).2.2 _ (List.mem_cons_of_mem _ name) _
      (List.mem_filterMap.mpr ⟨e,member,claimed val plain⟩) rfl

private theorem form (read : Modules.Form mixed path_ role file s m t) : Apart m.values.declarations m.places := by
  cases read with
  | source _ imps elems => exact defined elems (empty_imports imps)

theorem document_apart (read : Modules.Document label text file m frame) (own : frame = some p) :
    Apart m.declarations p := by
  cases read with
  | explicit_ => simp [Apart,Modules.interfaceOf,Declarations.declaredNames]
  | source _ _ _ parts =>
    unfold Modules.companion at own
    split at own
    · cases Option.some.inj own
      exact form parts
    · cases own

def Companions (g : ModuleGraph) := ∀ u ∈ g.modules, ViveProofs.Parser.Capture.ParsedSource g u

theorem restored_companions (ok : ModuleGraph.restore config src = .ok g) : Companions g :=
  fun _ hit => (ViveProofs.Parser.Capture.restore_document ok hit).2

theorem Physical.separate (comp : Companions g) (mem : u ∈ g.modules) (claim : Physical g u n) :
    n ∉ Declarations.declaredNames u.parsed.declarations.toList := by
  obtain ⟨_,loc,d,seen,p,val,rfl,plain⟩ := claim
  exact document_apart (comp u mem) loc d seen p val plain

end ViveProofs.Inference.Origins.Mixed
