-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Tasks.Ordinary.Branches
import Vive.Compiler.Correspondence.Tasks.History.Receipt

namespace Vive.Compiler.Correspondence.Tasks.Ordinary
open Core Reference

open Reply (Buffer Frames Edge Signature Atom)
open History (Coded)
open Library (word)

variable {buf : Buffer} {sig : Signature} {frames : Frames}

theorem transfer (h : Transfer n site (buf.layout sig))
    (env : Tracks (Atom.get frames) (Reply.initial n site (.joined true true)) slots)
    (codes : Coded buf frames.left) :
    let dst := delivered site (buf.layout sig)
    Coded dst slots ∧ dst.outcome true slots = Edge.outcome buf sig frames (.joined true true) := by
  let dst := delivered site (buf.layout sig)
  have values : Reply.fields slots dst.payload = Reply.fields frames.left buf.payload ++ Reply.fields frames.right sig.slots := by
    rw [(h.1.report env).fields]
    simp [origin,Buffer.layout,Reply.fields,Function.comp_def,Atom.get]
  have marker := h.2.report env
  have marks : Coded dst slots ∧ dst.code slots = buf.code frames.left := by
    cases flag : buf.status with
    | none => simp [dst,delivered,Buffer.layout,flag,Coded,Buffer.code]
    | some i =>
      have pos : dst.status = some site.left.slots[i]! := by simp [dst,delivered,Buffer.layout,flag]
      change Reply.Reports frames dst.status.toList _ slots at marker
      simp only [pos,Buffer.layout,flag,Option.toList,List.map_cons,List.map_nil] at marker
      have copied := marker.head
      obtain ⟨code,known⟩ := codes i flag
      have put : slots[site.left.slots[i]!]? = some (word code) := by
        rw [copied]
        simp [Atom.get,Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,known]
      constructor
      · intro j hit
        cases pos.symm.trans hit
        exact ⟨code,put⟩
      · unfold Buffer.code
        rw [pos,flag]
        change slots[site.left.slots[i]!]! = frames.left[i]!
        rw [Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,copied]
        rfl
  refine ⟨marks.1,?_⟩
  change Reply.classify (dst.code slots) (Reply.fields slots dst.payload) = _
  rw [marks.2,values,Reply.classify_append]
  rfl

end Vive.Compiler.Correspondence.Tasks.Ordinary
