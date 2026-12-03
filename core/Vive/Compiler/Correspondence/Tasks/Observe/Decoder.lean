-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Tasks.Observe.Error
import Vive.Compiler.Correspondence.Tasks.Reply.Monitor

namespace Vive.Compiler.Correspondence.Tasks.Observe
open Core Reference

open Reply (width Atom Path)

def inputs (n : Nat) : Cells Atom := (Array.range n).map (fun i => some (.left i))

theorem seeded {slots : Slots} (size : slots.size = n) : Tracks (Atom.get ⟨slots,#[]⟩) (inputs n) slots := by
  refine ⟨by simp [inputs,size],?_⟩
  intro i x hit
  cases at_ : (Array.range n)[i]? <;> simp [inputs,at_] at hit
  have id := (Array.getElem?_eq_some_iff.mp at_).2
  have lt := (Array.getElem?_eq_some_iff.mp at_).1
  simp at id lt
  have bound : i < slots.size := by omega
  subst_vars
  simp [Atom.get,bound,Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?]

def errorFields (root : Nat) (words : List UInt64) := Atom.left root :: words.map Atom.word

/-- The continuation decodes the status before reading any worker
    payload. The zero edge continues, four publishes Err(0), and
    each other status takes the refusal return. -/
structure Status (q : CheckedProc) (start slot : Nat) (ports : List Nat) (fields : List Atom) where
  success : Nat
  other : Nat
  failure : Nat
  trap : Nat
  zero : q.code[start]? = some (.step (.cmp .eq (.reg slot) (.lit 0)) success other)
  four : q.code[other]? = some (.step (.cmp .eq (.reg slot) (.lit 4)) failure trap)
  refused : q.code[trap]? = some (.ret false)
  error_ : {len // Path q true ports fields failure (inputs (width q)) len}

def readStatus [DecidableEq Instr] (q : CheckedProc) (start slot : Nat)
    (ports : List Nat) (fields : List Atom) : Result (Status q start slot ports fields) := do
  let some (.step _ yes other) := (q.code[start]? : Option Instr) | throw "missing status check"
  let some (.step _ failure trap) := (q.code[other]? : Option Instr) | throw "missing denial check"
  if h : q.code[start]? = some (.step (.cmp .eq (.reg slot) (.lit 0)) yes other) ∧
      q.code[other]? = some (.step (.cmp .eq (.reg slot) (.lit 4)) failure trap) ∧
      q.code[trap]? = some (.ret false) then
    let publish ← Reply.path q true ports fields failure (inputs (width q))
    return ⟨yes,other,failure,trap,h.1,h.2.1,h.2.2,publish⟩
  throw "the caller does not decode the launch and worker outcomes"

abbrev Decoder (q : CheckedProc) (start slot root : Nat) (outputs : List Nat) (words : List UInt64) :=
  Status q start slot (root :: outputs) (errorFields root words)

def decoder [DecidableEq Instr] (q : CheckedProc) (start slot root : Nat)
    (outputs : List Nat) (words : List UInt64) : Result (Decoder q start slot root outputs words) :=
  readStatus q start slot (root :: outputs) (errorFields root words)

end Vive.Compiler.Correspondence.Tasks.Observe
