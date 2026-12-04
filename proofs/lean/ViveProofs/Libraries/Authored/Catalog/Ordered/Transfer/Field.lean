-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Authored.Catalog.Ordered.Transfer.Input

namespace ViveProofs.Libraries.Authored.Catalog.Ordered

open Vive.Core Reference Library BTree
open StructuralKeys (Plan)
open IndexedSort (Post)

namespace Transfer

open BTree.Into

namespace Field

def step (x : Position) (mode : Into.Projection.Mode) (b : Bool) :=
  x.toBudget.spec (Into.Projection.Next.args x.v x.x x.s none) fun ok dst m =>
    let y := x.x.next b
    ∃ t, ok = decide x.x.live ∧ dst = Into.Projection.Next.args x.v y t (Into.Projection.field mode.values_ x.v x.x b) ∧
      m = mode.mem x.v x.x b x.mem ∧ Into.Consuming x.v t y ∧ Into.Step.Effect x.v x.x x.s b t

def empty (x : Tree) (set : Bool) :=
  let v := IndexedSort.ref (x.image set)
  x.toBudget.exact_ #[v,none] true #[v,word (if x.v.n=0 then 1 else 0)] x.mem

abbrev Source : Into.Projection.Method → Type
  | .create _ => Tree
  | .count _ => Position
  | .next _ _ => Position
  | .pairs => Position
  | .recycle => Recycle
  | .release _ => Position
  | .drop _ => Position
  | .makeSet => Capacity
  | .clearSet => Tree
  | .reuseSet => Sized
  | .lenSet => Tree
  | .readSet => Tree
  | .empty_ _ => Tree

def model : (op : Into.Projection.Method) → Source op → Requirement
  | .create mode, x => originate x (decide (mode = .set)) true
  | .count _, x => count x.toBudget (x.image_ true) x.x.length
  | .next mode b, x => step x mode b
  | .pairs, x => x.toBudget.exact_ #[some (x.image_ true),none] true #[none,some (x.image_ false)] x.mem
  | .recycle, x => x.toBudget.exact_ #[some (x.image_ true),none] (!decide x.x.live) (Into.Projection.Recycle.result x.v x.s x.x) x.mem
  | .release _, x => release x true
  | .drop _, x => discard x true
  | .makeSet, x => init x true
  | .clearSet, x => cleared x true
  | .reuseSet, x => kept x true
  | .lenSet, x => count x.toBudget (x.image true) x.v.n
  | .readSet, x => count x.toBudget (x.image true) x.v.n
  | .empty_ set, x => empty x set

theorem applies (op : Into.Projection.Method) (w : op.Impl p q) (x : Source op) : (model op x).run p q := by
  cases op with
  | create mode => exact x.toBudget.proved (Into.Projection.Create.worker w x.v x.fit.path)
  | count _ => exact x.toBudget.proved (Into.Projection.Count.worker w x.v x.s x.x)
  | next mode b =>
    obtain ⟨n,t,ran,ok⟩ := Into.Projection.worker (pol:=x.policy) (m:=x.mem) mode w x.fit x.active
    exact ⟨n,_,_,_,ran,t,rfl,rfl,rfl,ok⟩
  | pairs => exact x.toBudget.proved (Into.Projection.Pairs.worker w.down (x.image_ false))
  | recycle => exact x.toBudget.proved (Into.Projection.Recycle.worker w x.fit x.capacity x.active)
  | release _ => exact x.toBudget.proved (Into.Projection.Release.worker w x.active)
  | drop _ => exact x.toBudget.proved (Into.Projection.Dispose.worker w x.fit x.active)
  | makeSet =>
    obtain ⟨n,_,_,ran,h⟩ := Into.Projection.CreateSet.worker (pol:=x.policy) (m:=x.mem) w (UInt64.toNat_lt x.size)
    exact ⟨n,_,_,_,ran,rfl,h⟩
  | clearSet => exact x.toBudget.proved (Into.Projection.ClearSet.clear w x.fit)
  | reuseSet =>
    obtain ⟨n,out,ran,ok⟩ := Into.Projection.ClearSet.reuse (pol:=x.policy) (m:=x.mem) w x.fit x.capacity
    exact ⟨n,_,_,_,ran,out,rfl,rfl,rfl,ok⟩
  | lenSet => exact x.toBudget.proved (Into.Projection.Size.count w x.v)
  | readSet => exact x.toBudget.proved (Into.Projection.Size.worker w x.v)
  | empty_ set => exact x.toBudget.proved (Into.Projection.IsEmpty.worker w x.v)

def description : Into.Projection.Method → Description
  | .create _ => ⟨"BTree.Into.Projection.Create.worker",fit,opened,total,tracks⟩
  | .count _ => ⟨"BTree.Into.Projection.Count.worker",owned,lengthInfo,total,keep⟩
  | .next _ _ => ⟨"BTree.Into.Projection.worker",owned,next ++ ". Yields the selected field and releases the unselected owned field",exhausted,tracks⟩
  | .pairs => ⟨"BTree.Into.Projection.Pairs.worker",owned,"Recovers the unread pair iterator",total,"Transfers the complete iterator and preserves memory"⟩
  | .recycle => ⟨"BTree.Into.Projection.Recycle.worker",owned,reusing,occupied,preserved⟩
  | .release _ => ⟨"BTree.Into.Projection.Release.worker",owned,retiring,occupied,preserved⟩
  | .drop _ => ⟨"BTree.Into.Projection.Dispose.worker",owned,clearing,total,retiring⟩
  | .makeSet => ⟨"BTree.Into.Projection.CreateSet.worker","Word-sized requested reserve",acq,refuse,returned⟩
  | .clearSet => ⟨"BTree.Into.Projection.ClearSet.clear",fit,clearing,total,"Installs an unallocated empty set"⟩
  | .reuseSet => ⟨"BTree.Into.Projection.ClearSet.reuse",fit,clearing,total,reusing⟩
  | .lenSet => ⟨"BTree.Into.Projection.Size.count",fit,lengthInfo,total,keep⟩
  | .readSet => ⟨"BTree.Into.Projection.Size.worker",fit,lengthInfo,total,keep⟩
  | .empty_ _ => ⟨"BTree.Into.Projection.IsEmpty.worker",fit,"Returns one exactly for an empty collection",total,keep⟩

def rule (rs : List Record) (op : Into.Projection.Method) :=
  Ordered.reader (description op) (model op) (fun p q => Into.Projection.header? rs p q op) (fun w => applies op w.worker)

def registry (rs : List Record) : Registry := fun name _ =>
  match Into.Projection.methods.find? (·.name == name) with
  | some m => some (rule rs m)
  | none => none

end Field

end Transfer

end ViveProofs.Libraries.Authored.Catalog.Ordered
