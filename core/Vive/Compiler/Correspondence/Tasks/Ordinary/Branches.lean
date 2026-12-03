-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Tasks.Observe.Decoder
import Vive.Compiler.Correspondence.Tasks.Reply.Outcome

namespace Vive.Compiler.Correspondence.Tasks.Ordinary
open Core Reference

open Reply (Buffer Layout Atom Signature Edge Path)
open Observe (inputs Status)

abbrev ErrorExit (q : CheckedProc) (start : Nat) (outputs : List Nat) (words : List UInt64) :=
  {len // Path q true outputs (words.map Atom.word) start (inputs (Reply.width q)) len}

/-- A direct successful join enters the continuation immediately.
    A generated helper passes its combined status first. -/
inductive Receive (q : CheckedProc) (outputs : List Nat) (words : List UInt64) (start : Nat) : Option Nat → Type where
  | direct : Receive q outputs words start none
  | inherited (status : Status q start slot outputs (words.map Atom.word)) : Receive q outputs words start (some slot)

def receive [DecidableEq Instr] (q : CheckedProc) (outputs : List Nat) (words : List UInt64) (start : Nat) :
    (mark : Option Nat) → Result (Receive q outputs words start mark)
  | none => .ok .direct
  | some slot => do return .inherited (← Observe.readStatus q start slot outputs (words.map Atom.word))

def Receive.success {pc : Nat} : Receive q outputs words pc mark → Nat
  | .direct => pc
  | .inherited st => st.success

def delivered (site : Parallel.Site) (shape : Reply.Layout) : Buffer :=
  ⟨shape.inherited.map (site.left.slots[·]!),shape.first.map (site.left.slots[·]!) ++ shape.second.map (site.right.slots[·]!)⟩

def origin (s : Reply.Layout) := s.first.map Atom.left ++ s.second.map Atom.right

abbrev Transfer (n : Nat) (site : Parallel.Site) (shape : Reply.Layout) :=
  Reply.Matches (Reply.initial n site (.joined true true)) (delivered site shape).payload (origin shape) ∧
    Reply.Matches (Reply.initial n site (.joined true true)) (delivered site shape).status.toList
      (shape.inherited.toList.map Atom.left)

structure Branches (q : CheckedProc) (site : Parallel.Site) (shape : Reply.Layout) (outputs : List Nat) (words : List UInt64) where
  error_ : ErrorExit q site.unstarted outputs words
  left : q.code[site.leftOnly]? = some (.ret false)
  right : q.code[site.rightOnly]? = some (.ret false)
  neither : q.code[site.neither]? = some (.ret false)
  copies : Transfer (Reply.width q) site shape
  both : Receive q outputs words site.both (delivered site shape).status

def branches [DecidableEq Instr] (q : CheckedProc) (site : Parallel.Site) (shape : Reply.Layout)
    (outputs : List Nat) (words : List UInt64) : Result (Branches q site shape outputs words) := do
  let error_ ← Reply.path q true outputs (words.map Atom.word) site.unstarted (inputs (Reply.width q))
  if h : q.code[site.leftOnly]? = some (.ret false) ∧ q.code[site.rightOnly]? = some (.ret false) ∧
      q.code[site.neither]? = some (.ret false) ∧ Transfer (Reply.width q) site shape then
    let check ← receive q outputs words site.both (delivered site shape).status
    return ⟨error_,h.1,h.2.1,h.2.2.1,h.2.2.2,check⟩
  throw "unexpected refusal edge or output slot on the task parent"

end Vive.Compiler.Correspondence.Tasks.Ordinary
