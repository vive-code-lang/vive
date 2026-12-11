-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Diagnostics.Editor.Lexical.Execution
import Vive.Surface.ModuleGraph.Traversal

/-! Each physical unit of a lexical module graph is published by a specific resolver, reader and parser. -/
namespace ViveProofs.Diagnostics.Editor
open Vive.Core

namespace Lexical
open Vive.Analysis.IOOrder (Fallible)

open Vive.Surface ModuleGraph.Traversal
open Passed
local instance : LawfulMonad IO := inferInstanceAs (LawfulMonad (EStateM IO.Error IO.RealWorld))

/-- All output units are the result of resolving one label, reading
    its selected text and successfully parsing that text. -/
structure Input (reader : Reader Fallible) (unit : UnitSource) where
  caller : String
  site : Site
  doc : Document
  start : IO.RealWorld
  middle : IO.RealWorld
  finish : IO.RealWorld
  redirects : List String
  resolved : Passed (reader.resolve caller site unit.label) start ⟨unit.path,redirects⟩ middle
  source : Passed (reader.read caller site unit.label unit.path) middle doc finish
  chosen : unit.source = doc.text
  frame : Option Frame.Pending
  parsed : readGraphUnit unit.label unit.source unit.path = .ok (unit.parsed,frame)

private theorem published (run : readUnit s standalone label key from_ site wanted doc = .ok t) :
    ∃ syntax_ frame children_, readGraphUnit label doc.text key = .ok (syntax_,frame) ∧
      ¬s.byName.contains syntax_.name.text ∧ t = s.publish ⟨key,label,doc.text,syntax_⟩ frame doc.original children_ := by
  obtain ⟨⟨parsed,frame⟩,read,run⟩ := Result.bind_ok run
  repeat' first
    | (cases Except.ok.inj run; exact ⟨parsed,frame,_,read,by assumption,rfl⟩)
    | obtain ⟨_,_,run⟩ := Result.bind_ok run
    | simp only [pure_bind] at run
    | split at run
    | contradiction

/-- Presence in the output grows only when an open-file request
    publishes a fresh unit; closes and shared imports keep all units. -/
inductive Event (reader : Reader Fallible) (s : ReadState) : ForInStep ReadState → Prop
  | done (nil : s.pending = []) : Event reader s (.done s)
  | close (next : s.pending = .closeFile path :: rest) : Event reader s (.yield (s.complete path rest))
  | share (next : s.pending = .openFile label at_ site wanted :: rest)
      (hit : s.byPath[key]? = some index) : Event reader s (.yield (s.track label key rest redirects))
  | publish (input : Input reader unit)
      (next : s.pending = .openFile unit.label input.caller input.site wanted :: rest)
      (fresh : s.byPath[unit.path]? = none) (newName : ¬s.byName.contains unit.parsed.name.text) (deps : List Step) :
      Event reader s (.yield ((s.track unit.label unit.path rest input.redirects).publish unit input.frame input.doc.original deps))

theorem advance (run : Passed (ModuleGraph.Traversal.advance reader s) u step v) : Event reader s step := by
  simp only [ModuleGraph.Traversal.advance,pure_bind] at run
  split at run
  · rename_i nil
    cases (given.mp run).1
    exact .done nil
  · rename_i path rest next
    cases (given.mp run).1
    exact .close next
  · rename_i label at_ site wanted rest next
    obtain ⟨⟨key,redirects⟩,t,resolve,run⟩ := bind_iff.mp run
    split at run
    · exact (failed _ run).elim
    cases old : s.byPath[key]? with
    | some idx =>
      simp only [old] at run
      split at run
      · exact (failed _ run).elim
      cases (given.mp run).1
      exact .share next old
    | none =>
      simp only [old] at run
      obtain ⟨doc,stop,read,run⟩ := bind_iff.mp run
      split at run
      · rename_i state ok
        cases (given.mp run).1
        obtain ⟨parsed,frame,deps,typed,newName,rfl⟩ := published ok
        let input : Input reader ⟨key,label,doc.text,parsed⟩ := ⟨at_,site,doc,u,t,stop,redirects,resolve,read,rfl,frame,typed⟩
        exact .publish input next old newName deps
      · exact (failed _ run).elim

end Lexical

end ViveProofs.Diagnostics.Editor
