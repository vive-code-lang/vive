-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Header.Assembly
import Vive.Source.Blocks
import ViveProofs.CoreSyntax.Header.Dispatch

/-! Starting a physical declaration. An ordinary procedure opens a
    block. Methods and provider signatures are published immediately.
    Frames and assembly open separate kinds of blocks. -/
namespace ViveProofs.CoreSyntax.File
open Vive.Source
open Header (bind_iff)
open Vive.Surface.Frame (TypeNames)

structure Draft where
  module_ : Module
  owner : Option Declaration

def draft (s : Blocks.State) : Draft := ⟨s.result,s.current⟩

def Draft.pushed (s : Draft) (d : Declaration) : Draft :=
  {s with module_.declarations := s.module_.declarations.push d}

def Draft.opened (s : Draft) (d : Declaration) : Draft := {s with owner := some d}

def header (line : Line) : Declaration := {header := line}

def layout (line : Line) : Declaration :=
  let pub := line.words.take 2 == ["pub","frame"] && !(line.words.drop 2).isEmpty
  {header := if pub then {line with content := .text line.words.tail} else line, exported := pub}

theorem declaration_eq (line : Line) : Blocks.declaration line = layout line := by
  unfold Blocks.declaration layout
  generalize line.words = ws
  split
  · simp
  rename_i other
  cases fields : ws.drop 2 with
  | nil => simp
  | cons n fs =>
    have diff : ws.take 2 ≠ ["pub","frame"] := by
      intro eq
      apply other n fs
      simpa [eq,fields] using (List.take_append_drop 2 ws).symm
    simp [diff]

theorem layout_shape (line : Line) :
    layout line = header line ∨
      ∃ n fs, line.words = "pub"::"frame"::n::fs ∧
        layout line = {header := {line with content := .text ("frame"::n::fs)},exported := true} := by
  rw [←declaration_eq]
  unfold Blocks.declaration
  split
  · rename_i n fs h
    right; exact ⟨n,fs,h,by simp [h]⟩
  · left; rfl

def annotated (line : Line) (p : Procedure) : Declaration := {header := line,procedure := some p}

def Places (words : List String) := ∀ word ∈ words, ∃ p, Vive.SourceSlots.parse word = .ok p

def Open (line : Line) (s z : Draft) : Prop :=
  let d := File.layout line
  match d.words with
  | "extern" :: _ | "method" :: _ => ∃ p, Header.Declared line.words p ∧ s.pushed (annotated line p) = z
  | "proc" :: _ => ∃ p, Header.Declared line.words p ∧ s.opened (annotated line p) = z
  | "frame" :: _ :: fields => Places fields ∧ s.opened d = z
  | "asm" :: _ => ∃ p, Header.Assembly d.words p ∧ s.opened (annotated line p) = z
  | _ => s.pushed d = z

theorem no_names (d : Declaration) : ({} : TypeNames).declaration d = d := by rfl
theorem no_body_names (d : Declaration) : ({} : TypeNames).coreBody d = d := by rfl

private theorem places (f : String → String) (u : Unit) :
    (forM words (fun w => discard (Vive.SourceSlots.parse w))).mapError f = .ok u ↔ Places words := by
  cases u
  have err (x : Except String Unit) : x.mapError f = .ok () ↔ x = .ok () := by
    cases x <;> simp [Except.mapError]
  simp only [err,Places]
  induction words with
  | nil => simp [pure,Except.pure]
  | cons w ws ih =>
    simp only [List.forM_cons,bind_iff,ih,List.forall_mem_cons]
    cases Vive.SourceSlots.parse w <;> simp [discard,Functor.mapConst,Functor.map,Except.map]

private theorem parse (ln : Line) : (header ln).parseProcedure = .ok p ↔ Header.Declared ln.words p :=
  Header.declared_iff (d := header ln) rfl

private theorem project {p : α → Prop} {f : α → β} {q : β → Prop} :
    (∃ z, (∃ y, p y ∧ f y = z) ∧ q z) ↔ ∃ y, p y ∧ q (f y) :=
  ⟨fun ⟨_,⟨y,h,e⟩,post⟩ => ⟨y,h,e.symm ▸ post⟩,fun ⟨y,h,post⟩ => ⟨_,⟨y,h,rfl⟩,post⟩⟩

theorem header_iff (s : Blocks.State) :
    (∃ t, s.header {} line = .ok t ∧ draft t = z) ↔ Open line (draft s) z := by
  simp only [Blocks.State.header,declaration_eq,no_names,Open]
  rcases layout_shape line with eq | ⟨name,fs,_,eq⟩ <;> rw [eq]
  · have pr (p : Procedure) : ({header := line} : Declaration).parseProcedure = .ok p ↔ Header.Declared line.words p := parse line
    have raw (p : Procedure) : ({header := line} : Declaration).parseAssembly = .ok p ↔
        Header.Assembly ({header := line} : Declaration).words p := Header.assembly_iff
    unfold header
    generalize ({header := line} : Declaration).words = ws at raw ⊢
    split <;> simp [bind_iff,pure,Except.pure,Blocks.State.publish,draft,Draft.pushed,Draft.opened,annotated,pr,raw,places,project]
    simp [and_assoc,exists_and_left]
  · simp [Declaration.words,Line.words,Instruction.words,bind_iff,pure,Except.pure,draft,Draft.opened,places,project,and_assoc,exists_and_left]

end ViveProofs.CoreSyntax.File
