-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Sync.Native.Pair

/-! Execution of a parsed C caller and one conditional launch. A worker runs through private blocks until the next primitive invocation. Each side choice then services one such invocation of the selected actor. Only returned actors can rejoin. Both early branches run the same interpreter on the corresponding emitted labels. -/
namespace Vive.C.Sync.Native

open Callback.Workers (Program Mode Return Term concrete Algebra)
open Joined (Side)
open Atomic (Heap)

def params : List Mode := [⟨.word,true⟩]

def open_ (p : Program) (alg : Algebra W V) (n : Nat) (sym : String) :=
  (boot p sym params [.vacant]).bind (seek p alg n)

def endAt (out : Run LiveHead) : Option (Run (Return UInt64 Descriptor)) :=
  match out.state with
  | .ret r => some ⟨r,out.history,out.heap⟩
  | _ => none

def resume (p : Program) (n : Nat) (text : String) (h : Heap) (start : Cursor UInt64 Descriptor) := do
  let head ← seek p concrete n start
  endAt (←drain p n text [] head h n)

def together (p : Program) (n : Nat) (text : String) (h : Heap) (b : Branch UInt64 Descriptor)
    (accepted : Bool) (order : List Side) : Option (Run (Return UInt64 Descriptor)) := do
  if !accepted then resume p n text h b.decline else
    let pair ← startPair p concrete n b
    let result ← schedule p n text pair h order
    let next ← rejoin b result.state
    (resume p n text result.heap next).map (Run.prepend result.history)

def go (p : Program) (n : Nat) (text : String) (pre : Run LiveHead) (launch : Bool) (order : List Side) :=
  match pre.state with
  | .fork q => (together p n text pre.heap q launch order).map (Run.prepend pre.history)
  | _ => endAt pre

def run (p : Program) (n : Nat) (text sym : String) (choices : Choices) (launch : Bool) (order : List Side) (h : Heap) := do
  let begin_ ← open_ p concrete n sym
  let pre ← drain p n text choices begin_ h n
  go p n text pre launch order

theorem began {p : Program} (h : open_ p symbols (cost p) sym = some a) (x : Keys) (bound : Holds p n) :
    open_ p concrete n sym = some (Bind.head x.env.map a) := by
  obtain ⟨state,first_,rest⟩ := Option.bind_eq_some.mp h
  have init := Bind.boot (args := [.vacant]) (sym := sym) (p := p) (ms := params) x.env.map
  rw [first_] at init
  unfold open_
  change boot p sym params [.vacant] = some (Bind.cursor x.env.map state) at init
  rw [init]
  exact Bind.seek (preserves x.env) rest bound

end Vive.C.Sync.Native
