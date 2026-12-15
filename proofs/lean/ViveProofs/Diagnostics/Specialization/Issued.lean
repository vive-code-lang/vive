-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Diagnostics.Specialization.Positions
import ViveProofs.Diagnostics.Specialization.Restored

/-! Original source command of any explicit fault retained by the native root selector. -/
namespace ViveProofs.Diagnostics.Specialization
open Vive.Core

open Signatures (FaultAt)

def retarget (r : FaultAt original q pc) (h : Clone.Header q d) (rows : d.body = q.body) :
    FaultAt original d pc :=
  {r with related := r.related.trans (.same h rows),outputRow := by rw [rows]; exact r.outputRow}

theorem issued {o : Admission.Origin} (input : o.Produces p concrete excluded g) (b : Build g root)
    (site : FaultAt b.check.image.program target pc) : Nonempty (FaultAt p target pc) := by
  have plain : site.current.words = ["fault"] := (congrArg Line.words site.matches_.symm).trans site.spelling
  cases producer input b.check.built site.member with
  | copy origin => exact (origin.after site.related).linked.faultAt site.outputRow plain
  | direct _ direct => exact (direct.noFault site.inputRow site.spelling).elim

theorem fresh {pc : Nat} {o : Admission.Origin} (input : o.Produces p concrete excluded g) (b : Build g root)
    (restored : Sites.Retains b.check.graph.procs qs) (mem : q ∈ qs) (fault : q.code[pc]? = some .fault) :
    Nonempty (FaultAt p q.decl pc) := by
  obtain ⟨old,found,keep⟩ := restored _ mem
  rw [keep.code] at fault
  obtain ⟨site⟩ := Signatures.rechecked b.check.accepted found fault
  exact issued input b (retarget site keep.header keep.body)

theorem reachable_fault {pc : Nat} (checked : Vive.Core.check p = .ok g) (selected : g.reachableNamed root = .ok (graph,assigned_))
    (member : q ∈ graph.procs) (fault : q.code[pc]? = some .fault) :
    Nonempty (FaultAt p q.decl pc) := by
  obtain ⟨o,accepted⟩ := check_bodies checked
  obtain ⟨all,chosen,done⟩ := Result.bind_ok selected
  obtain ⟨maybe,reuse,done⟩ := Result.bind_ok done
  cases maybe with
  | some original =>
    cases done
    exact Signatures.fault accepted ((KeyLower.sourceGraph_workers reuse).2.2 _ member).1 fault
  | none =>
    obtain ⟨recheck,_,restored⟩ := Sites.instances done
    exact fresh accepted ⟨all,chosen,recheck⟩ restored member fault

structure Source (files : Vive.Source.Files) (target : Proc) (pc : Nat) where
  program : Program
  site : FaultAt program target pc
  capture : Capture files site

theorem sourceOf (parsed : Vive.Frontend.fromFiles files = .ok ds) (c : FaultAt ds.program q pc) :
    Nonempty (Source files q pc) := by
  obtain ⟨cap⟩ := Capture.make c parsed rfl
  exact ⟨⟨_,c,cap⟩⟩

theorem Source.literal (h : Source files d pc) (mode : Captured.Textual files h.capture.path h.capture.text) :
    ∃ loc : Captured.Literal h.capture.path h.capture.text h.site.line,
      loc.declared d.sourceName ∧ h.site.current.location = s!"{h.capture.path}:{loc.instruction.original.number}" := by
  obtain ⟨cmd,name_⟩ := Captured.source h.capture.original h.capture.loaded
  obtain ⟨src,same⟩ := cmd.linked mode
  exact ⟨src,by rw [h.site.header.2.1]; exact src.name (same name_),h.site.location.symm.trans src.instruction.address⟩

end ViveProofs.Diagnostics.Specialization
