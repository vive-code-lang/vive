-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Adapter.Structure
import Vive.Core.Reference.Library.Adapter.Cases

/-! A displaced resident can be returned in a Result or Option.
    Word clients may also return a tag and value in separate slots. -/
namespace Vive.Core.Reference.Library.Collection.Dense.Edit
open Adapter

inductive Format where
  | pair | result | optional
  deriving DecidableEq, Repr

def Format.sums : List Format := [.result,.optional]

structure ReplyKind where
  format : Format
  scalar : Bool

def receiver? (proc : CheckedProc) (arity : Nat) : Option (Ty × List (Ty × Bool)) := do
  let (Ty.buf elem,true)::xs := proc.decl.args.map (fun s => (s.ty,s.live)) | none
  guard (xs.take arity == List.replicate arity (Ty.word,true))
  return (elem,xs.drop arity)

/-- A named type alone cannot distinguish two sum encodings.
    Check the actual returned value before selecting either interpretation. -/
def replies (scalar : Bool) : List (Ty × Bool) → List ReplyKind
  | [(.word,false),(.word,false)] => [⟨.pair,scalar⟩]
  | [(.named ..,false)] => Format.sums.map (fun f => ⟨f,scalar⟩)
  | _ => []

def replyShapes (proc : CheckedProc) (arity : Nat) (displaced : Bool) : List ReplyKind := Id.run do
  let some (elem,out) := receiver? proc arity | return []
  let scalar := !displaced || elem == .word
  return (replies scalar out).filter fun k => if k.format == .pair then scalar else displaced

def replyArgs (format : Format) (xs : Array α) (empty : α) :=
  match format with | .pair => (xs.push empty).push empty | _ => xs.push empty

/-- An extraction returns the item on success. An incoming offer
    either retains its input as a copy or returns the refused item. -/
private def send (num : UInt64 → α) (wrap : α → β) (sum : List α → β)
    (format : Format) (xs : Array β) (ok incoming : Bool) (item : α) : Array β :=
  let tag := num (if ok then 0 else 1)
  let carry := if incoming then format != .pair && !ok else ok
  let value := if carry then item else num 0
  match format with
  | .pair => (xs.push (wrap tag)).push (wrap value)
  | .result => xs.push (sum [tag,value])
  | .optional => xs.push (sum (if carry then [num 1,item] else [num 0]))

def reply (format : Format) (xs : Slots) (ok : Bool) (item : Value) (incoming := false) :=
  send Value.word some (fun ys => some (.record ys)) format xs ok incoming item

def response (format : Format) (xs : Structured W V) (ok : Bool) (item : Payload W V) (incoming := false) :=
  send (fun n => .word (.lit n)) Payload.symbol (fun xs => .object (.tuple xs)) format xs ok incoming item

theorem argsEval (format : Format) (e : Env W V) (s : Structured W V) :
    e.structured.slots (replyArgs format s .vacant) = replyArgs format (e.structured.slots s) none := by
  cases format <;> simp only [replyArgs,Env.slots,Array.map_push] <;> rfl

theorem replyEval (format : Format) (ok incoming : Bool) (e : Env W V) (s : Structured W V) (item : Payload W V) :
    e.structured.slots (response format s ok item incoming) = reply format (e.structured.slots s) ok (item.value e) incoming := by
  cases format <;> cases ok <;> cases incoming <;>
    simp only [response,reply,send,Bool.false_eq_true,↓reduceIte,Env.slots,Array.map_push,Payload.render] <;> rfl

end Vive.Core.Reference.Library.Collection.Dense.Edit
