-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Header.Assembly
import Vive.Source.Blocks
import ViveProofs.CoreSyntax.Header.Dispatch

/-! Starting a physical declaration. An ordinary procedure opens a
    block. Methods and provider signatures are published immediately.
    Frames, tables and assembly open separate kinds of blocks. -/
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

def annotated (line : Line) (p : Procedure) : Declaration := {header := line,procedure := some p}

def Places (words : List String) := ∀ word ∈ words, ∃ p, Vive.SourceSlots.parse word = .ok p

def Open (line : Line) (s z : Draft) : Prop :=
  let d := header line
  match d.words with
  | "foreign" :: _ | "method" :: _ => ∃ p, Header.Declared line.words p ∧ s.pushed (annotated line p) = z
  | "proc" :: _ => ∃ p, Header.Declared line.words p ∧ s.opened (annotated line p) = z
  | "frame" :: _ :: fields => Places fields ∧ s.opened d = z
  | "table" :: _ => s.opened d = z
  | "asm" :: _ => ∃ p, Header.Assembly d.words p ∧ s.opened (annotated line p) = z
  | _ => s.pushed d = z

theorem no_names (d : Declaration) : ({} : TypeNames).declaration d = d := by rfl
theorem no_body_names (d : Declaration) : ({} : TypeNames).coreBody d = d := by rfl

private theorem one_place (word : String) : (∃ val, Blocks.framePlace word = .ok val) ↔ ∃ p, Vive.SourceSlots.parse word = .ok p := by
  cases h : Vive.SourceSlots.parse word <;> simp [Blocks.framePlace,h,bind,Except.bind,pure,Except.pure]

private theorem places (fields : List String) : (∃ ps, fields.mapM Blocks.framePlace = .ok ps) ↔ Places fields := by
  induction fields with
  | nil => simp [Places,pure,Except.pure]
  | cons x xs ih =>
    simp only [Places,List.forall_mem_cons] at *
    rw [←one_place,←ih,List.mapM_cons]
    cases Blocks.framePlace x <;> cases xs.mapM Blocks.framePlace <;> simp [bind,Except.bind,pure,Except.pure]

private theorem parse (ln : Line) : (header ln).parseProcedure = .ok p ↔ Header.Declared ln.words p :=
  Header.declared_iff (d := header ln) rfl

private theorem project {p : α → Prop} {f : α → β} {q : β → Prop} :
    (∃ z, (∃ y, p y ∧ f y = z) ∧ q z) ↔ ∃ y, p y ∧ q (f y) :=
  ⟨fun ⟨_,⟨y,h,e⟩,post⟩ => ⟨y,h,e.symm ▸ post⟩,fun ⟨y,h,post⟩ => ⟨_,⟨y,h,rfl⟩,post⟩⟩

theorem header_iff (s : Blocks.State) :
    (∃ t, s.header {} line = .ok t ∧ draft t = z) ↔ Open line (draft s) z := by
  simp only [Blocks.State.header,no_names,Open]
  have pr (p : Procedure) : ({header := line} : Declaration).parseProcedure = .ok p ↔ Header.Declared line.words p := parse line
  have raw (p : Procedure) : ({header := line} : Declaration).parseAssembly = .ok p ↔
      Header.Assembly ({header := line} : Declaration).words p := Header.assembly_iff
  unfold header
  generalize ({header := line} : Declaration).words = ws at raw ⊢
  split <;> simp [bind_iff,pure,Except.pure,Blocks.State.publish,draft,Draft.pushed,Draft.opened,annotated,pr,raw,← places,project]

end ViveProofs.CoreSyntax.File
