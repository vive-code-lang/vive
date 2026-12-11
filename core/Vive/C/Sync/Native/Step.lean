-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Sync.Native.Frame

/-! Private C execution proceeds one labeled block at a time. Calls enter their actual parsed definitions. A name outside the parsed private graph issues its observed parameters. The public interactions are such a request, a fork or a terminal return. The scheduler can pause between any two local blocks. -/
namespace Vive.C.Sync.Native

open Callback.Workers (Code Program Block Arm Fork Call Return Cell Slots Store gather init assign put Algebra)
open Callback (Status)

def Cursor.write (s : Cursor W V) (next : Store W V) (target : String) :=
  {s with frame := s.frame.write next target}

def resolve (p : Program) (site : Call) := if site.buffer.isSome then none else Callback.Workers.find p site.symbol

def invoke (p : Program) (c : Cursor W V) (site : Call) : Option (Step W V) := do
  let args ← c.frame.capture site.args
  let saved := Saved.mk c.frame site
  match resolve p site with
  | none => return .yielded (.pending ⟨saved,c.stack,args⟩)
  | some fn =>
    let entry ← start fn (site.args.map (·.mode)) args
    return .cont ⟨entry,saved::c.stack⟩

def stop (s : Cursor W V) (b : Status) : Option (Step W V) :=
  let result := s.frame.ret b
  match s.stack with
  | [] => some (.yielded (.ret result))
  | caller::tail => (back caller tail result).map .cont

def split_ (p : Program) (s : Cursor W V) (gate : Fork) : Option (Step W V) := do
  let lhs ← launch p s.frame gate.left
  let rhs ← launch p s.frame gate.right
  return .yielded (.fork ⟨s,gate,lhs,rhs⟩)

def block (p : Program) (a : Algebra W V) (s : Cursor W V) (op : Block) : Option (Step W V) :=
  let cells := init s.frame.cells
  match op with
  | .ret b => stop s b
  | .set xs label => (assign a cells xs).map fun after_ => .cont (s.write after_ label)
  | .branch rel x y yes no =>
    (Callback.Workers.branch a cells rel x y).map fun tag => .cont (s.write cells (if tag then yes else no))
  | .extract i tag dst yes no =>
    (Callback.Workers.extract a cells i tag dst yes no).map fun (l,r) => .cont (s.write r l)
  | .call call => invoke p s call
  | .fork gate => split_ p s gate
  | .borrow .. | .head .. => none

def step (p : Program) (a : Algebra W V) (s : Cursor W V) :=
  (s.frame.fn.syntax_.fetch s.frame.pc).bind (block p a s)

def seek (p : Program) (a : Algebra W V) : Nat → Cursor W V → Option (Head W V)
  | 0,_ => none
  | n+1,c => do
    match ←step p a c with
    | .yielded event => some event
    | .cont next => seek p a n next

def next (p : Program) (alg : Algebra W V) (n : Nat) (q : Question W V) (r : Return W V) :=
  (q.answer r).bind (seek p alg n)

abbrev cost (p : Program) := Callback.Workers.budget p

def boot (p : Program) (symbol : String) (modes : List Callback.Workers.Mode) (args : Slots W V) :=
  (enter p symbol modes args).map Cursor.first

end Vive.C.Sync.Native
