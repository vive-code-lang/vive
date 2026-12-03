-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Lexical.Host.Binding
import ViveProofs.Scheduling.Lexical.Host.Certificate

namespace ViveProofs.Scheduling.Lexical.Host
open Vive.Core Reference

open Vive.Compiler.Correspondence.Lexical
open Borrowed (Actual Actuals Formal Formals)
open ViveProofs.Scheduling.Admission (Origin)

/-- Scalar input lanes in the source signature. A borrowed
    descriptor introduces its named view separately. -/
def words (inputs : List HostInput) : Packet :=
  inputs.filterMap fun x => match x with | .word n => some n | _ => none

private theorem head (given : supply k f x = some (v,bs)) :
    Borrowed.packet (v::args) = words [x] ++ Borrowed.packet args := by
  unfold supply at given
  split at given <;> cases given <;> rfl

private theorem supplied (ok : supplyAll k fs xs = some (args,bs)) : Borrowed.packet args = words xs := by
  induction fs generalizing k xs args bs with
  | nil => cases xs <;> cases ok; rfl
  | cons f fs ih =>
    cases xs with
    | nil => cases ok
    | cons x xs =>
      obtain ⟨⟨v,first⟩,given,ok⟩ := Option.bind_eq_some.mp ok
      obtain ⟨⟨args,bs⟩,tail,eq⟩ := Option.bind_eq_some.mp ok
      cases eq
      rw [head given,ih tail]
      cases x <;> simp [words]

theorem packet (h : start data params xs = some (args,mem)) : Borrowed.packet args = words xs := by
  obtain ⟨⟨args,_⟩,ok,eq⟩ := Option.map_eq_some.mp h
  cases eq
  exact supplied ok

/-- The typed profile's premise refers only to the authored
    declaration and the words in the external argument list. -/
def accepted (src : Result Borrowed.Program) (name : String) (inputs : List HostInput) :=
  ∃ p d, src = .ok p ∧ p.find name = some d ∧ d.decl.inputs.contains (words inputs)

variable {α : Type} [Origin α] {src : Result α}

theorem domains (c : Certificate src compiled name target nominal layout)
    (valid : nominal → accepted (src.map Origin.program) name inputs)
    (init : start data c.lexical.entry.defn.decl.params inputs = some (args,mem)) :
    Domains nominal c.lexical.entry.defn.decl args := by
  intro yes
  obtain ⟨p,d,found,read,ok⟩ := valid yes
  have original : src.map Origin.program = .ok (Origin.program c.original) := by simp [c.resolved,Except.map]
  cases Except.ok.inj (found.symm.trans original)
  cases Option.some.inj (read.symm.trans c.lexical.entry.body)
  simpa [Borrowed.Declaration.accepts,packet init] using ok

end ViveProofs.Scheduling.Lexical.Host
