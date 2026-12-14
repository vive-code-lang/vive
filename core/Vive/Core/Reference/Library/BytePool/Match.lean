-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.BytePool.Spelling.Image
import Vive.Core.Reference.Library.BytePool.Access

namespace Vive.Core.Reference.Library.BytePool.Match
open Machine

structure Input where
  r : Request
  query : ByteView
  item : Entry
  hit : r.row=some item
  inside : item.within r.pool

namespace Input
def pair (x : Input) : Bytes.Order.Pair := ⟨x.item.image x.r.pool,x.query,x.r.mem⟩
def same (x : Input) := Bytes.Order.Guard.same x.pair
def word_ (x : Input) : UInt64 := if x.same then 1 else 0

theorem same_iff (x : Input) : x.same ↔ x.item.size.toNat=x.query.length ∧
    ∀ i<x.query.length,x.r.pool.bytes[x.item.lo+i]! = Bytes.byte x.r.mem x.query i := by
  rw [same,Bytes.Order.Guard.same_iff]
  change (x.item.size.toNat=x.query.length ∧
    ∀ i<min x.item.size.toNat x.query.length,Bytes.byte x.r.mem (x.item.image x.r.pool) i=Bytes.byte x.r.mem x.query i) ↔ _
  by_cases h : x.item.size.toNat=x.query.length
  · simp only [h,Nat.min_self,true_and]
    constructor <;> intro eq i lt
    · rw [←Entry.at_ x.inside x.r.mem i (by omega)];exact eq i lt
    · rw [Entry.at_ x.inside x.r.mem i (by omega)];exact eq i lt
  · simp [h]

def args (x : Input) (v : Option Value) :=
  #[x.r.input false,Bytes.view x.query,some (.reference (.word x.r.id)),v]
end Input

def spec (x : Input) : Adapter.Call :=
  ⟨x.args none,x.r.mem,x.r.policy,0,true,x.args (word x.word_),x.r.mem⟩

open Adapter
private inductive Mark where | id | size deriving DecidableEq
private inductive Part where | pool | query | slice | view deriving DecidableEq
private abbrev Obj := Adapter.Payload Mark Part
private abbrev Slot := Symbol Mark Obj
private def env (x : Sample Input.same b) : Env Mark Part where
  scalar | .id => x.val.r.id | .size => x.val.item.size
  object
    | .pool => .reference x.val.r.pool.record
    | .query => .byteView x.val.query
    | .slice => x.val.item.slice x.val.r.pool
    | .view => .byteView x.val.pair.left
  policy := x.val.r.policy
  memory _ := x.val.r.mem
private abbrev world (b : Bool) := World.structured (env (b:=b))
private def atom (k : Part) : Slot := .object (.atom k)
private def result (b : Bool) : Slot := .word (.lit (if b then 1 else 0))
private def row (item : Slot) := #[atom .pool,atom .query,.object (.ref (.word (.ref .id))),item]
private def key (item : Slot) := #[atom .pool,.word (.ref .id),item]

private def selected (p : Checked) (b : Bool) : Summarize (world b) p := fun q f m => do
  if h : f=key .vacant then
    let k ← Access.certify? .spelling p q
    return ⟨true,key (atom .slice),m,k.cost,false,fun x => by
      have run := k.executes x.val.r
      have pick : Key.result x.val.r=some (x.val.item.slice x.val.r.pool) := by
        rw [Key.result,x.val.hit];exact Entry.selected x.val.inside
      simp only [Adapter.Call.runs,Access.spec,Key.spec] at run
      rw [pick] at run
      rw [h]
      exact run,by intro no;contradiction⟩
  none

private def opening : ObjectShape.Opening := ⟨⟨1,1,[]⟩,.toBytes⟩
private theorem projected (x : Input) (view : liveAt s i=.ok (.byteView x.pair.left))
    (size : readArg s n=.ok x.item.size) :
    runOp pol s m (.object (.view dst i (.lit 0) n opening)) =
      .ok ⟨true,s.set! dst (Bytes.view x.pair.left),m⟩ := by
  have raw : readByteView s i = .ok (x.item.image x.r.pool) := by rw [readByteView,view];rfl
  have zero : readArg s (.lit 0) = .ok 0 := rfl
  have fit : x.item.size.toNat<2^64 := x.item.size.toNat_lt
  have byElement : (ObjectShape.OpenMode.toBytes != ObjectShape.OpenMode.fromBytes)=true := rfl
  simp [runOp,objectOp,bind,Except.bind,pure,Except.pure,raw,zero,size,opening,ObjectShape.Opening.byElement,byElement,Entry.image,Nat.not_le.mpr fit,Input.pair]

private def primitive (b : Bool) (op : Op) (f : Template Mark Obj) (m : Nat) :
    Option (Adapter.Effect (world b) op f m) := match op with
  | .len dst i =>
    if h : f.object? i=some (.atom .slice) then
      some ⟨true,f.set! dst (.word (.ref .size)),m,fun x => by
        have len : readLength ((world b x).slots f) i=.ok x.val.item.size.toNat := by
          rw [readLength,(world b x).held h]
          change Except.ok (x.val.item.hi-x.val.item.lo)=_
          rw [Entry.hi,Nat.add_sub_cancel_left]
        simp only [runOp,len,Env.put,bind,Except.bind,pure,Except.pure,UInt64.ofNat_toNat];rfl⟩
    else none
  | .host (.shareBytes dst i) =>
    if h : f.object? i=some (.atom .slice) then
      some ⟨true,f.set! dst (atom .view),m,fun x => by
        have get : liveAt ((world b x).slots f) i=.ok (x.val.item.slice x.val.r.pool) := (world b x).held h
        simp only [runOp,hostOp,hostResult,get,Entry.shared x.val.inside,Env.put,bind,Except.bind,pure,Except.pure];rfl⟩
    else none
  | .object (.view dst i (.lit 0) n ⟨⟨1,1,[]⟩,.toBytes⟩) =>
    if h : f.object? i=some (.atom .view) ∧ f.number? n=some (.ref .size) then
      some ⟨true,f.set! dst (atom .view),m,fun x => by
        dsimp only;rw [Env.put];exact projected x.val ((world b x).held h.1) ((world b x).arg h.2)⟩
    else none
  | .equalViews dst i j =>
    if h : f.object? i=some (.atom .view) ∧ f.object? j=some (.atom .query) then
      some ⟨true,f.set! dst (result b),m,fun x => by
        have right : readByteView ((world b x).slots f) j=.ok x.val.query := by
          rw [readByteView,(world b x).held h.2];rfl
        have same : equalViewValues ((world b x).slots f) ((world b x).memory m) i j = .ok b :=
          (Bytes.Order.Guard.result x.val.pair ((world b x).held h.1) right).trans (congrArg Except.ok x.property)
        dsimp only;rw [runOp,same,Env.put];rfl⟩
    else none
  | .drop i =>
    if h : f.object? i=some (.atom .view) then
      some ⟨true,f.set! i .vacant,m,fun x => by
        simp only [runOp,(world b x).held h,Env.put,bind,Except.bind,pure,Except.pure]
        change Except.ok (Effect.mk true _ (release (.byteView _) _))=_
        rw [release];rfl⟩
    else none
  | op => structured? env op f m

private def paths (p : Checked) : Cases spec Bool Mark Obj p where
  all := [false,true]
  covers := by decide
  classify := Input.same
  world := world
  pattern b := ⟨row .vacant,true,row (result b),0⟩
  meaning _ x := by unfold spec Input.word_;rw [x.property];rfl
  reader b := {worker := selected p b,primitive := primitive b}

def certify? (p : Checked) := (paths p).certify?

end Vive.Core.Reference.Library.BytePool.Match
