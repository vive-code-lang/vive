-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Adapter.Structure
import Vive.Core.Reference.Library.Adapter.Layout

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

/-- Total workers cannot distinguish Err(0) from Some(0) by their
    runtime value alone. Select by the declared payload widths. -/
def Format.sum? (p : Checked) (name : String) : Option Format := do
  let r ← p.findRecord? name
  match r.cases with
  | [(_,0),(_,1)] => some .optional
  | [(_,1),(_,1)] => some .result
  | _ => none

/-- A checked sum supplies the encoding. Other nominal layouts must
    match the actual returned slots on every branch. -/
def Format.alternatives (p : Checked) (name : String) :=
  match Format.sum? p name with | some f => [f] | none => Format.sums

def Format.outputs (p : Checked) : List (Ty × Bool) → List Format
  | [(.word,false),(.word,false)] => [.pair]
  | [(.named name _,false)] => Format.alternatives p name
  | _ => []

def allocationReplies (p : Checked) (proc : CheckedProc) :=
  match proc.decl.args.map (fun s => (s.ty,s.live)) with
  | [(.word,true),(.named name _,false)] => Format.alternatives p name
  | _ => []

def replyShapes (p : Checked) (proc : CheckedProc) (arity : Nat) (displaced : Bool) : List ReplyKind := Id.run do
  let some (elem,out) := receiver? proc arity | return []
  let scalar := !displaced || elem == .word
  return (Format.outputs p out).filterMap fun f => if f != .pair || scalar then some ⟨f,scalar⟩ else none

def itemShapes (p : Checked) (proc : CheckedProc) (arity : Nat) : List ReplyKind :=
  match receiver? proc arity with
  | some (t,(item,true)::out) => if t == item then (Format.outputs p out).map (fun f => ⟨f,t == .word⟩) else []
  | _ => []

/-- The certificate carries the chosen signature and its checked execution. -/
structure Selected {I : F → Type} (forms : List F) (spec : (f : F) → I f → Call) (p : Checked) (proc : CheckedProc) where
  form : F
  shape : form ∈ forms
  worker : Implementation (spec form) p proc

def Selected.read? {I : F → Type} {spec : (f : F) → I f → Call}
    (read : (f : F) → Option (Implementation (spec f) p proc)) : Option (Selected forms spec p proc) :=
  forms.attach.findSome? fun ⟨f,h⟩ => (read f).map (Selected.mk f h)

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
/-- How the reply uses the last worker slot. -/
inductive Flow where
  | status | extract | offer | exchange
  deriving DecidableEq

private def source (flow : Flow) (args out : Array α) :=
  match flow with | .status => #[] | .offer => args | _ => out

private def slots (flow : Flow) (out : Array α) (last : α) :=
  match flow with | .status => out | .extract => out.pop | _ => out.pop.push last

private def onRefusal (flow : Flow) (ok : Bool) :=
  flow == .offer || (flow == .exchange && !ok)

/-- A status preserves all slots. Extracting replaces the last output.
    Offering returns the last input on refusal. A consuming exchange
    returns the displaced item on success and the input on refusal. -/
def returned (f : Format) (d : Call) (flow := Flow.extract) : Call :=
  let args := if flow = .extract then d.args.pop else d.args
  let item := (source flow d.args d.out).back?.join.getD (.word 0)
  let out := slots flow d.out (if f == .pair then some item else none)
  { d with args:=replyArgs f args none, ok:=true, out:=reply f out d.ok item (onRefusal flow d.ok) }

private def payload? (v : Symbol W (Payload W V)) :
    Option {t : Payload W V // ∀ e : Env W V, t.value e = (e.structured.value v).getD (.word 0)} :=
  match v with
  | .word n => some ⟨.word n,fun _ => rfl⟩
  | .object t => some ⟨t,fun _ => rfl⟩
  | .vacant => some ⟨.word (.lit 0),fun _ => rfl⟩
  | .saved _ => none

private theorem prefix_ (e : Env W V) (s : Template W V) :
    e.slots s.pop = (e.slots s).pop := by simp [Env.slots]

def adapt? [DecidableEq W] [DecidableEq V] (format : Format)
    (frame : Option Layout) (c : Family spec K W (Payload W V) p)
    (structured : ∀ b x, ∃ e : Env W V, c.world b x = e.structured)
    (q : CheckedProc) (flow := Flow.extract) : Option (Implementation (returned format (flow:=flow) ∘ frame.elim id Layout.apply ∘ spec) p q) := do
  if flow == .status && format != .pair then
    let some (Ty.named name _) := q.decl.args.getLast?.map (·.ty) | none
    guard (sum? p name == some format)
  let project : (f : Option Layout) → c.Projection (f.elim id Layout.apply)
    | none => fun b => some ⟨c.pattern b,fun _ => rfl⟩
    | some l => fun b => l.template? (c.reader b) (c.pattern b)
  c.inspect? (returned format (flow:=flow) ∘ frame.elim id Layout.apply) (fun b => do
    let ⟨t,selected⟩ ← project frame b
    let args := if flow = .extract then t.args.pop else t.args
    let src := source flow t.args t.out
    let slot := src.back?.getD .vacant
    let ⟨item,eq⟩ ← payload? slot
    let kept := slots flow t.out (if format == .pair then item.symbol else .vacant)
    let out := { t with args:=replyArgs format args .vacant, ok:=true,
                        out:=response format kept t.ok item (onRefusal flow t.ok) }
    return ⟨out,fun x => by
      obtain ⟨e,same⟩ := structured b x
      simp only [Function.comp_apply,←selected x]
      rw [same]
      have back : (e.structured.slots src).back?.join = e.structured.value slot := by
        simp only [slot,Env.slots,Array.back?,Array.size_map,Array.getElem?_map]
        cases src[src.size-1]? <;> rfl
      have push (s : Structured W V) v : e.structured.slots (s.push v) =
          (e.structured.slots s).push (e.structured.value v) := Array.map_push
      cases flow <;> simp only [src,source] at back
      all_goals simp only [out,args,kept,Pattern.eval,returned,source,slots,argsEval,replyEval,reduceCtorEq,↓reduceIte,
        push,prefix_,back,eq]
      all_goals try rfl
      all_goals by_cases copy : format == .pair <;> simp only [copy,↓reduceIte,Payload.render,eq]
      all_goals rfl⟩) q

def read? [DecidableEq W] [DecidableEq V] (format : Format)
    (c : Cases spec K W (Payload W V) p)
    (structured : ∀ b x, ∃ e : Env W V, c.world b x = e.structured)
    (q : CheckedProc) (flow := Flow.extract) : Option (Implementation (returned format (flow:=flow) ∘ spec) p q) :=
  format.adapt? none c.family structured q flow

end Format

end Vive.Core.Reference.Library.Collection.Dense.Edit
