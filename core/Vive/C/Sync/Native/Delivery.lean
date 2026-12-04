-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Sync.Native.Service

/-! A private execution continues until its next external request or completion. The symbolic checker supplies a specified word reply at the actual primitive and follows all of the private caller restorations. Any matching physical operation takes the mapped C execution to the mapped endpoint. -/
namespace Vive.C.Sync.Native

open Callback.Workers (Algebra Term Preserves Env Program Return concrete)
open Joined (Sends)
open Scheduled (Note)
open Atomic (Heap)
open Bind (head)

def symbols : Algebra Term Nat where
  word := .word
  length := .length
  plus := .plus
  times := .times
  test := fun pred x y => match x,y with
    | .word a,.word b => some (pred.holds a b)
    | _,_ => none

theorem preserves (e : Env) : Preserves e.map symbols concrete := by
  refine ⟨fun _ => rfl,fun _ => rfl,fun _ _ => rfl,fun _ _ => rfl,?_⟩
  intro pred x y v eq
  simp only [symbols] at eq
  split at eq <;> first | assumption | contradiction

def next (p : Program) (alg : Algebra W V) (n : Nat) (q : Question W V) (r : Return W V) :=
  (q.answer r).bind (seek p alg n)

def post (p : Program) (current : TestHead) (r : Recipe) : Option TestHead := do
  let .pending q := current | none
  guard (q.fits r)
  next p symbols (cost p) q r.leaf.returned

structure Delivery where
  next_ : LiveHead
  note : Note
  heap : Heap

def send (p : Program) (n : Nat) (text : String) (current : LiveHead) (key : Option UInt64) (h : Heap) :
    Option Delivery := do
  let .pending q := current | none
  let v ← read text q key h
  let after_ ← next p concrete n q v.value
  return ⟨after_,v.note,v.after_⟩

def Holds (p : Program) (n : Nat) := cost p ≤ n

theorem sent {r : Recipe} {x : Keys} (ok : Holds p n) (matched : post p before r = some after_)
    (lib : Atomic.Checked text) (alloc : (r.note x).call.allocation selected) (sends : Sends h (r.note x) k) :
    send p n text (head x.env.map before) selected h = some ⟨head x.env.map after_,r.note x,k⟩ := by
  cases before <;> try contradiction
  rename_i q
  have fit : q.fits r := by
    by_cases yes : q.fits r
    · exact yes
    · simp [post,guard,yes] at matched
      cases matched
  simp only [post,guard,fit,↓reduceIte] at matched
  change next p symbols (cost p) q _ = some after_ at matched
  obtain ⟨c,restore,go⟩ := Option.bind_eq_some.mp matched
  have next_ := Bind.seek (preserves x.env) go ok
  have request := answered fit lib alloc sends
  simp [send,head,request,next,Bind.answer,restore,next_]

end Vive.C.Sync.Native
