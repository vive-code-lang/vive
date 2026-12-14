-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Adapter.Structure
import Vive.Core.Reference.Library.Adapter.Cases

/-! Return a removed value as a tag and a word, or as one sum
    whose success arm owns the resident. Refusal carries zero. -/
namespace Vive.Core.Reference.Library.Collection.Dense.Edit
open Adapter

inductive ReplyKind where
  | pair | packedWord | packedOwner
  deriving DecidableEq, Repr

def ReplyKind.boxed (k : ReplyKind) := k != .pair
def ReplyKind.scalar (k : ReplyKind) := k != .packedOwner

/-- Only the terminal representation varies. Index inputs stay live. -/
def replyShape? (proc : CheckedProc) (arity : Nat) (displaced : Bool) : Option ReplyKind := do
  let (Ty.buf elem,true)::xs := proc.decl.args.map (fun s => (s.ty,s.live)) | none
  guard (xs.take arity == List.replicate arity (Ty.word,true))
  match xs.drop arity with
  | [(.word,false),(.word,false)] =>
    guard (!displaced || elem == .word)
    return .pair
  | [(.named _ _,false)] =>
    guard displaced
    return if elem == .word then .packedWord else .packedOwner
  | _ => none

def replyArgs (boxed : Bool) (xs : Array α) (empty : α) :=
  if boxed then xs.push empty else (xs.push empty).push empty

def reply (boxed : Bool) (xs : Slots) (ok : Bool) (item : Value) : Slots :=
  let tag := Value.word (if ok then 0 else 1)
  let value := if ok then item else .word 0
  if boxed then xs.push (some (.record [tag,value]))
  else (xs.push (some tag)).push (some value)

def response (boxed : Bool) (slots : Structured W V) (ok : Bool) (item : Payload W V) : Structured W V :=
  let tag := Payload.word (.lit (if ok then 0 else 1))
  let value := if ok then item else .word (.lit 0)
  if boxed then slots.push (.object (Payload.tuple [tag,value]))
  else (slots.push tag.symbol).push value.symbol

theorem argsEval (boxed : Bool) (e : Env W V) (s : Structured W V) :
    e.structured.slots (replyArgs boxed s .vacant) = replyArgs boxed (e.structured.slots s) none := by
  cases boxed <;> simp only [replyArgs,Bool.false_eq_true,↓reduceIte,Env.slots,Array.map_push] <;> rfl

theorem replyEval (boxed ok : Bool) (e : Env W V) (s : Structured W V) (item : Payload W V) :
    e.structured.slots (response boxed s ok item) = reply boxed (e.structured.slots s) ok (item.value e) := by
  cases boxed <;> cases ok <;>
    simp only [response,reply,Bool.false_eq_true,↓reduceIte,Env.slots,Array.map_push,Payload.render] <;> rfl

end Vive.Core.Reference.Library.Collection.Dense.Edit
