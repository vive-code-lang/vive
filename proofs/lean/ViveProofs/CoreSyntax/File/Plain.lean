-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Source.Module.Reader
import Vive.Core.Result.Lists
import ViveProofs.CoreSyntax.File.Bodies
import ViveProofs.CoreSyntax.File.Index

/-! The physical file path in the public Core reader. The source
    selects this path when the declaration pass needs no logical
    headers or mixed-language directives. -/
namespace ViveProofs.CoreSyntax.File
open Vive.Source
open Rows (Row)
open Header (bind_iff)

/-- Check for directives both at top level and inside a procedure. -/
def physical (slice : Substring) :=
  (Bodies.directive {} {} ⟨0,slice⟩ none).isNone && !(Bodies.logicalHead slice || AssemblyText.header slice)

def direct (source : String) := !needsFrameImports source && !Rows.any source (!physical ·)

def Original (p : Option FrameSource) :=
  let frame := p.getD {}
  frame.expansion = none ∧
    (∀ n : Nat, frame.headers[n]? = none) ∧ ∀ n : Nat, frame.interfaces[n]? = none

theorem Original.none : Original none := ⟨rfl,by simp,by simp⟩

private theorem simple (at_ : physical (r : Row).slice)
    (raw : ctx.headers[r.number]? = none) (clear : ctx.interfaces[r.number]? = none) : Local ctx r := by
  simp only [physical,Bool.and_eq_true,Bool.not_eq_true',Option.isNone_iff_eq_none] at at_
  obtain ⟨normal,body⟩ := at_
  obtain ⟨_,instructions⟩ := Bool.or_eq_false_iff.mp body
  intro cur
  cases cur with
  | none => simpa [Vive.Source.Bodies.directive,raw,clear] using normal
  | some d =>
    have closed : ¬(Rows.nesting r.slice 0 != 0 && r.slice.trimLeft.front != '|') := by
      unfold Bodies.directive at normal
      simp only [Id.run,pure_bind] at normal
      repeat' first | split at normal | cases normal
      all_goals assumption
    simp [Bodies.directive,instructions,clear,closed,Id.run]

def scope (file : Option String) (imports : FrameInterface) (prep : Option FrameSource) :=
  bodyContext file imports (prep.getD {})

theorem contextShapes (file imports prepared) :
    (bodyContext file imports prepared).shapes = (prepared.localScope imports).shapes := rfl

private theorem same_rows (h : direct source) (frame : Original prep) (doc : Document source rows stop) :
    Plain (scope file imports prep) rows := by
  have no : Vive.Source.Rows.any source (!physical ·) = false := by simpa using (Bool.and_eq_true_iff.mp h).2
  intro r mem
  have empty : (scope file imports prep).sites = #[] := by simp [scope,bodyContext,frame.1]
  refine ⟨?_, (requirePlain_iff ..).mpr (by simp [empty])⟩
  apply simple (raw := frame.2.1 _) (clear := frame.2.2 _)
  cases e : physical r.slice
  · have bad : Vive.Source.Rows.any source (!physical ·) := doc.any_iff.mpr ⟨_,mem,by simp [e]⟩
    rw [no] at bad
    cases bad
  · rfl

theorem parseCore_unexpanded (absent : needsFrameImports text = false) (frame : Original prep) :
    parseCore text file imports prep = coreBodies text file imports (prep.getD {}) := by
  have unexpanded := frame.1
  cases prep <;> simp only [Option.getD] at unexpanded
  all_goals simp only [parseCore,Vive.Source.standaloneFrame,absent,Bool.false_eq_true,if_false,pure_bind,unexpanded,Option.getD]

/-- An accepted layout cannot use a key claimed by a type. -/
theorem distinct_layout (accepted : checkFrameNames frames typeSite = .ok ())
    (found : frames[key]? = some frame) : typeSite key = none := by
  unfold checkFrameNames at accepted
  rw [Std.HashMap.forIn_eq_forIn_toList] at accepted
  obtain ⟨_,walk,_⟩ := Vive.Core.Result.bind_ok accepted
  refine Vive.Core.Result.each (p := fun entry => typeSite entry.1 = none)
    walk ?_ (key,frame) (Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr found)
  rintro ⟨n,f⟩ prev ack step
  dsimp only at step ⊢
  cases h : typeSite n <;> simp_all [pure,Except.pure,Line.problem,bind,Except.bind]

theorem parseCore_plain (h : direct text) (frame : Original prep) (input : Document text rows stop) :
    parseCore text file imports prep = .ok m ↔ (prep.getD {}).checkNames imports = .ok () ∧
      ∃ b, Read (Block (scope file imports prep)) rows (initial file) b ∧
        b.current = none ∧ b.result = m := by
  have absent : needsFrameImports text = false := by simpa using (Bool.and_eq_true_iff.mp h).1
  have local_ := same_rows (file := file) (imports := imports) h frame input
  rw [parseCore_unexpanded absent frame,coreBodies]
  cases (prep.getD {}).checkNames imports with
  | error _ => simp [bind,Except.bind]
  | ok u =>
    cases u
    simpa [bind,Except.bind,scope] using read_iff input local_

theorem parseCore_iff (h : direct text) (input : Document text rows stop) :
    parseCore text file imports = .ok m ↔
      ∃ b, Read (Block (bodyContext file imports {})) rows (initial file) b ∧
        b.current = none ∧ b.result = m := by
  have empty : ({} : FrameSource).checkNames imports = .ok () := by
    have nil {α : Type} : (∅ : Std.HashMap String α).toList = [] := List.isEmpty_iff.mp (by simp [Std.HashMap.isEmpty_toList])
    simp [FrameSource.checkNames,checkFrameNames,Std.HashMap.forIn_eq_forIn_toList,nil,bind,Except.bind,pure,Except.pure]
  simpa only [Option.getD,scope,empty,true_and] using
    parseCore_plain (file := file) (imports := imports) (m := m) h Original.none input

theorem empty_names (file : Option String) : (bodyContext file {} {}).calls.nominals = {} := by rfl

end ViveProofs.CoreSyntax.File
