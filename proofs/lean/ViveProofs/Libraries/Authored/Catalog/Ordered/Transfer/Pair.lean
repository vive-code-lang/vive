-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Authored.Catalog.Ordered.Transfer.Input

namespace ViveProofs.Libraries.Authored.Catalog.Ordered

open Vive.Core Reference Library BTree
open StructuralKeys (Plan)
open IndexedSort (Post)

namespace Transfer

open BTree.Into

namespace Pair

def step (x : Position) (b : Bool) :=
  x.toBudget.spec (Into.Reader.args x.v x.x x.s none) fun ok dst m =>
    let y := x.x.next b
    ∃ t, ok = decide x.x.live ∧ dst = Into.Reader.args x.v y t (Into.Step.output x.v x.x b) ∧
      m = x.mem ∧ Into.Consuming x.v t y ∧ Into.Step.Effect x.v x.x x.s b t

theorem advance (w : Into.Reader.Layout p q b) (x : Position) : (step x b).run p q := by
  obtain ⟨n,t,ran,spec⟩ := Into.Reader.worker (pol:=x.policy) (m:=x.mem) w x.fit x.active
  exact ⟨n,_,_,_,ran,t,rfl,rfl,rfl,spec⟩

structure ArenaInput extends Budget where
  v : Arena

abbrev Source : Into.Method → Type
  | .direct _ | .releaseMap => ArenaInput
  | .init => Capacity
  | .length => Tree
  | .open_ => Tree
  | .count => Position
  | .front => Position
  | .back => Position
  | .free => Position
  | .reuse => Recycle
  | .drop => Position
  | .clear => Tree
  | .clearReuse => Sized

def model : (op : Into.Method) → Source op → Requirement
  | .direct set, x => x.toBudget.exact_ #[some (Drop.item x.v set)] true #[none] (Drop.physical x.v x.mem)
  | .releaseMap, x => x.toBudget.exact_ #[some x.v.object] (decide (x.v.n=0)) #[Empty.kept x.v] (Empty.after_ x.v x.mem)
  | .init, x => init x false
  | .length, x => count x.toBudget x.v.object x.v.n
  | .open_, x => originate x false false
  | .count, x => count x.toBudget (x.image_ false) x.x.length
  | .front, x => step x false
  | .back, x => step x true
  | .free, x => release x false
  | .reuse, x => x.toBudget.exact_ (Into.Reuse.args x.v x.s x.x) (!decide x.x.live) (Into.Reuse.result x.v x.s x.x) x.mem
  | .drop, x => discard x false
  | .clear, x => cleared x false
  | .clearReuse, x => kept x false

theorem applies (op : Into.Method) (w : op.Impl p q) (x : Source op) : (model op x).run p q := by
  cases op with
  | init =>
    obtain ⟨n,_,_,ran,h⟩ := Vacancy.Init.worker (pol:=x.policy) (m:=x.mem) w (UInt64.toNat_lt x.size)
    exact ⟨n,_,_,_,ran,rfl,h⟩
  | direct set => exact x.toBudget.proved (Drop.map w.down x.v set)
  | releaseMap => exact x.toBudget.proved (Empty.map w.down x.v)
  | length => exact x.toBudget.proved (Length.count w.down x.v)
  | open_ => exact x.toBudget.proved (Into.Open.worker w.down x.v x.fit.path)
  | count => exact x.toBudget.proved (Into.length w.down x.v x.s x.x)
  | front => exact advance w x
  | back => exact advance w x
  | free => exact x.toBudget.proved (Into.Empty.worker w.down x.active)
  | reuse => exact x.toBudget.proved (Into.Reuse.worker w.down x.fit x.capacity x.active)
  | drop => exact x.toBudget.proved (Into.Drop.worker w x.fit x.active)
  | clear => exact x.toBudget.proved (Into.Clear.worker w x.fit)
  | clearReuse =>
    obtain ⟨n,out,ran,ok⟩ := Into.ClearReuse.worker (pol:=x.policy) (m:=x.mem) w x.fit x.capacity
    exact ⟨n,_,_,_,ran,out,rfl,rfl,rfl,ok⟩

def description : Into.Method → Description
  | .direct _ => ⟨"BTree.Into.Drop.map","An ordered map or set of disposable items",
      "Disposes every resident in reverse storage order",total,"Releases the links, sparse storage and nodes"⟩
  | .releaseMap => ⟨"BTree.Into.Empty.map","An ordered map","Retires the empty map",
      "A nonempty map is returned intact","Releases the exact capacity and owner identities on success"⟩
  | .init => ⟨"BTree.Vacancy.Init.worker","Word-sized requested reserve",acq,refuse,returned⟩
  | .length => ⟨"BTree.Length.count",fit,lengthInfo,total,keep⟩
  | .open_ => ⟨"BTree.Into.Open.worker",fit,opened,total,tracks⟩
  | .count => ⟨"BTree.Into.length",owned,lengthInfo,total,keep⟩
  | .front => ⟨"BTree.Into.Reader.worker",owned,next,exhausted,tracks⟩
  | .back => ⟨"BTree.Into.Reader.worker",owned,next,exhausted,tracks⟩
  | .free => ⟨"BTree.Into.Empty.worker",owned,retiring,occupied,preserved⟩
  | .reuse => ⟨"BTree.Into.Reuse.worker",owned,reusing,occupied,preserved⟩
  | .drop => ⟨"BTree.Into.Drop.worker",owned,clearing,total,retiring⟩
  | .clear => ⟨"BTree.Into.Clear.worker",fit,clearing,total,"Installs an unallocated empty map"⟩
  | .clearReuse => ⟨"BTree.Into.ClearReuse.worker",fit,clearing,total,reusing⟩

def rule (rs : List Record) (op : Into.Method) :=
  Ordered.reader (description op) (model op) (fun p q => Into.header? rs p q op) (fun w => applies op w.worker)

def registry (rs : List Record) : Registry := fun name _ =>
  match Into.methods.find? (·.name == name) with
  | some m => some (rule rs m)
  | none => none

end Pair

end Transfer

end ViveProofs.Libraries.Authored.Catalog.Ordered
