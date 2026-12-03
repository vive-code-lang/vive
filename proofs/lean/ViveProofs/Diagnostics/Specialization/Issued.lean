-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Diagnostics.Specialization.Positions
import ViveProofs.Diagnostics.Specialization.Restored

/-! Original source command of any explicit fault retained by the native root selector. -/
namespace ViveProofs.Diagnostics.Specialization
open Vive.Core

open Signatures (FaultAt Linked)

inductive InputOf (initial : Program) (graph : Checked) (root : String) : Program → Prop where
  | own : InputOf initial graph root initial
  | library (parse : Vive.Frontend.fromFiles KeySources.files = .ok d) (needed : Nonempty (Dependency graph root)) :
      InputOf initial graph root d.program

structure Command (input : Program) (graph : Checked) (root : String) (target : Proc) (pc : Nat) where
  original : Program
  source : InputOf input graph root original
  site : FaultAt original target pc

def retarget (r : FaultAt original q pc) (h : Clone.Header q d) (rows : d.body = q.body) :
    FaultAt original d pc :=
  {r with related := r.related.trans (.same h rows),outputRow := by rw [rows]; exact r.outputRow}

def Command.move (c : Command p g root d pc) (h : Clone.Header d d') (rows : d'.body = d.body) :
    Command p g root d' pc := ⟨c.original,c.source,retarget c.site h rows⟩

theorem issued {o : Admission.Origin} (input : o.Produces p concrete excluded g) (b : Build g root)
    (site : FaultAt b.check.image.program target pc) : Nonempty (Command p g root target pc) := by
  have plain : site.current.words = ["fault"] := (congrArg Line.words site.matches_.symm).trans site.spelling
  cases producer input b.check.built site.member with
  | copy origin =>
    obtain ⟨own⟩ := (origin.after site.related).linked.faultAt site.outputRow plain
    exact ⟨⟨_,.own,own⟩⟩
  | template used read_ parent shape =>
    have original := (Linked.derived _ parent shape).after site.related
    obtain ⟨row⟩ := original.faultAt site.outputRow plain
    exact ⟨⟨_,.library read_ (required b.chosen used),row⟩⟩
  | direct _ direct => exact (direct.noFault site.inputRow site.spelling).elim

theorem fresh {pc : Nat} {o : Admission.Origin} (input : o.Produces p concrete excluded g) (b : Build g root)
    (restored : Sites.Retains b.check.graph.procs qs) (mem : q ∈ qs) (fault : q.code[pc]? = some .fault) :
    Nonempty (Command p g root q.decl pc) := by
  obtain ⟨old,found,keep⟩ := restored _ mem
  rw [keep.code] at fault
  obtain ⟨site⟩ := Signatures.rechecked b.check.accepted found fault
  exact issued input b (retarget site keep.header keep.body)

theorem reachable_fault {pc : Nat} (checked : Vive.Core.check p = .ok g) (selected : g.reachableNamed root = .ok (graph,assigned_))
    (member : q ∈ graph.procs) (fault : q.code[pc]? = some .fault) :
    Nonempty (Command p g root q.decl pc) := by
  obtain ⟨o,accepted⟩ := check_bodies checked
  obtain ⟨all,chosen,done⟩ := Result.bind_ok selected
  obtain ⟨maybe,reuse,done⟩ := Result.bind_ok done
  cases maybe with
  | some original =>
    cases done
    obtain ⟨src⟩ := Signatures.fault accepted ((KeyLower.sourceGraph_workers reuse).2.2 _ member).1 fault
    exact ⟨⟨_,.own,src⟩⟩
  | none =>
    obtain ⟨recheck,_,restored⟩ := Sites.instances done
    exact fresh accepted ⟨all,chosen,recheck⟩ restored member fault

structure Source (files : Vive.Source.Files) (graph : Checked) (root : String) (target : Proc) (pc : Nat) where
  program : Program
  site : FaultAt program target pc
  capture : Capture files site
  required : capture.snapshot = files ∨ (capture.snapshot = KeySources.files ∧ Nonempty (Dependency graph root))

theorem Command.sourceOf (parsed : Vive.Frontend.fromFiles files = .ok ds) (c : Command ds.program g root q pc) :
    Nonempty (Source files g root q pc) := by
  obtain ⟨src,from_,at_⟩ := c
  cases from_ with
  | own =>
    obtain ⟨cap,eq⟩ := Capture.make at_ (.inl rfl) parsed rfl
    exact ⟨⟨_,at_,cap,.inl eq⟩⟩
  | library read need =>
    obtain ⟨cap,eq⟩ := Capture.make (files := files) at_ (.inr rfl) read rfl
    exact ⟨⟨_,at_,cap,.inr ⟨eq,need⟩⟩⟩

theorem Source.literal (h : Source files g root d pc) (mode : Captured.Textual h.capture.snapshot h.capture.path h.capture.text) :
    ∃ loc : Captured.Literal h.capture.path h.capture.text h.site.line,
      loc.declared d.sourceName ∧ h.site.current.location = s!"{h.capture.path}:{loc.instruction.original.number}" := by
  obtain ⟨cmd,name_⟩ := Captured.source h.capture.original mode.toReads h.capture.loaded
  obtain ⟨src,same⟩ := cmd.linked mode
  exact ⟨src,by rw [h.site.header.2.1]; exact src.name (same name_),h.site.location.symm.trans src.instruction.address⟩

end ViveProofs.Diagnostics.Specialization
