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

namespace Format
/-- An extraction replaces the last output. A consuming offer keeps
    that slot vacant and returns the input on refusal. -/
def returned (f : Format) (d : Call) (incoming := false) : Call :=
  let args := if incoming then d.args else d.args.pop
  let source := if incoming then d.args else d.out
  let item := source.back?.join.getD (.word 0)
  let prefix_ := d.out.pop
  let out := if incoming then prefix_.push (if f == .pair then some item else none) else prefix_
  { d with args:=replyArgs f args none, ok:=true, out:=reply f out d.ok item incoming }

private def payload? (v : Symbol W (Payload W V)) :
    Option {t : Payload W V // ∀ e : Env W V, t.value e = (e.structured.value v).getD (.word 0)} :=
  match v with
  | .word n => some ⟨.word n,fun _ => rfl⟩
  | .object t => some ⟨t,fun _ => rfl⟩
  | .vacant => some ⟨.word (.lit 0),fun _ => rfl⟩
  | .saved _ => none

private theorem prefix_ (e : Env W V) (s : Template W V) :
    e.slots s.pop = (e.slots s).pop := by simp [Env.slots]

def read? [DecidableEq W] [DecidableEq V] (format : Format)
    (c : Cases spec K W (Payload W V) p)
    (structured : ∀ b x, ∃ e : Env W V, c.world b x = e.structured)
    (q : CheckedProc) (incoming := false) : Option (Implementation (returned format (incoming:=incoming) ∘ spec) p q) :=
  c.family.inspect? (returned format (incoming:=incoming)) (fun b => do
    let t := c.pattern b
    let args := if incoming then t.args else t.args.pop
    let source := if incoming then t.args else t.out
    let slot := source.back?.getD .vacant
    let ⟨item,eq⟩ ← payload? slot
    let kept := if incoming then t.out.pop.push (if format == .pair then item.symbol else .vacant) else t.out.pop
    let out := { t with args:=replyArgs format args .vacant, ok:=true,
                        out:=response format kept t.ok item incoming }
    return ⟨out,fun x => by
      obtain ⟨e,same⟩ := structured b x
      change out.eval (c.world b x) = returned format (incoming:=incoming) (t.eval (c.world b x))
      rw [same]
      have back : (e.structured.slots source).back?.join = e.structured.value slot := by
        simp only [slot,Env.slots,Array.back?,Array.size_map,Array.getElem?_map]
        cases source[source.size-1]? <;> rfl
      have push (s : Structured W V) v : e.structured.slots (s.push v) =
          (e.structured.slots s).push (e.structured.value v) := Array.map_push
      cases incoming <;> simp only [source,Bool.false_eq_true,↓reduceIte] at back
      all_goals simp only [out,args,kept,Pattern.eval,returned,argsEval,replyEval,Bool.false_eq_true,↓reduceIte,
        push,prefix_,back,eq]
      by_cases copy : format == .pair <;> simp only [copy,↓reduceIte,Payload.render,eq]
      rfl⟩) q

end Format

end Vive.Core.Reference.Library.Collection.Dense.Edit
