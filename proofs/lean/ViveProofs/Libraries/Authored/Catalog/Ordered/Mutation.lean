-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Authored.Catalog.Ordered.Tickets
import ViveProofs.Libraries.Authored.Catalog.Ordered.Shared
import ViveProofs.Libraries.BTree.Mutable.Header

namespace ViveProofs.Libraries.Authored.Catalog.Ordered

open Vive.Core Reference Library BTree

namespace Mutation

open BTree.Mutable
open IndexedSort (reg ref)
open Ordered.Shared (Position)

structure Change (k : StructuralKeys.Plan) extends Position k where
  rank : Nat
  live : rank < v.n
  value : Value

abbrev Source : Method → StructuralKeys.Plan → Type
  | .put | .key => Change
  | .all | .values | .entire => TreeAt
  | _ => Position

def begin_ (x : TreeAt k) := x.toBudget.spec (BTree.Mutable.Open.args x.v none)
  (BTree.Mutable.Open.post x.v x.policy x.mem (Traversal.needed x.v x.z))

def step (x : Position k) (b : Bool) :=
  x.toBudget.spec (args x.v x.cut x.paths) fun ok vals mem =>
    ∃ out, ok = Range.useful x.cut ∧ vals = nextOut x.v x.cut x.paths b out ∧ mem = x.mem ∧
      Range.Ready x.v (x.cut.next b) out ∧ Range.Shift.Update x.paths out x.cut b

def model : (op : Method) → Keyed.Model (Source op)
  | .all => fun _ x => begin_ x
  | .entire => fun _ x => begin_ x
  | .values => fun _ x => begin_ x
  | .front => fun _ x => step x false
  | .back => fun _ x => step x true
  | .put => fun _ x =>
      let new := Entry.Replace.tree x.v x.rank x.live x.value
      x.toBudget.spec (putArgs x.v x.cut x.paths x.rank x.value) fun ok vals mem =>
        ok = true ∧ vals = putOut new x.cut x.paths ∧ mem = x.mem ∧ Range.Ready new x.cut x.paths ∧ BTree.Valid new
  | .close => fun _ x => x.toBudget.exact_ #[some (iterator x.v x.cut x.paths),none] true
      #[none,some x.v.object] (Close.after_ x.v x.cut x.paths x.mem)
  | .len => fun _ x =>
      let it := ref (iterator x.v x.cut x.paths)
      x.toBudget.exact_ #[it,none] true #[it,reg x.cut.length] x.mem
  | .key => fun _ x =>
      let item := ref (ticketOf x.v x.cut x.paths x.rank)
      x.toBudget.exact_ #[item,none] true #[item,ref (x.v.key x.rank)] x.mem

theorem start (impl : BTree.Mutable.Open.Layout p q) (x : TreeAt k) : (begin_ x).run p q := by
  obtain ⟨n,s,mem,ran,receipt⟩ := BTree.Mutable.Open.worker (m:=x.mem) (pol:=x.policy) impl x.tree
  exact ⟨n,_,_,_,ran,s,rfl,rfl,receipt⟩

theorem advance (impl : BTree.Mutable.Reader.Layout p q b) (x : Position k) : (step x b).run p q := by
  obtain ⟨n,out,ran,ready_,shift⟩ := BTree.Mutable.Reader.worker (m:=x.mem) (pol:=x.policy) impl x.ready
  exact ⟨n,_,_,_,ran,out,rfl,rfl,rfl,ready_,shift⟩

theorem applies (op : Method) (impl : op.Impl p q) (x : Source op key) : (model op key x).run p q := by
  cases op with
  | all | entire | values => exact start impl x
  | front | back => exact advance impl x
  | put =>
    obtain ⟨n,ran⟩ := Put.worker (m:=x.mem) (pol:=x.policy) impl x.v x.live x.value x.cut x.paths
    exact ⟨n,_,_,_,ran,rfl,rfl,rfl,ready x.live x.value x.ready,Entry.Replace.valid x.live x.value x.valid⟩
  | close => exact x.toBudget.proved (Close.worker impl x.v x.cut x.paths)
  | len => exact x.toBudget.proved (BTree.Mutable.Length.worker impl x.v x.cut x.paths)
  | key => exact x.toBudget.proved (BTree.Mutable.Key.worker impl x.v x.cut x.paths x.rank)

def info (op : Method) : Description :=
  let valid := "A full-map iterator with ready paths and exact remaining count"
  let entry := "A ticket from a full-map iterator, holding the original key and vacant slot"
  let empty := "An exhausted iterator refuses and is returned intact"
  match op with
  | .all | .values | .entire => ⟨"BTree.Mutable.Open.worker",domain,
      "Transfers the tree to a full iterator with two paths and exact count",
      "Returns the original map and releases an acquired front path on second grant denial","Staged path receipts"⟩
  | .front | .back => ⟨"BTree.Mutable.Reader.worker",valid,
      "Transfers the chosen endpoint payload and returns an entry ticket with the advanced paths",empty,"Preserves memory"⟩
  | .put => ⟨"BTree.Mutable.Put.worker",entry,"Restores the key and replacement at the original rank","Always returns",
      "Preserves ordered shape, remaining interval, path readiness and memory"⟩
  | .len => ⟨"BTree.Mutable.Length.worker",valid,"Returns the exact remaining count","Always returns",keep⟩
  | .key => ⟨"BTree.Mutable.Key.worker",entry,"Borrows the original key","Always returns",keep⟩
  | .close => ⟨"BTree.Mutable.Close.worker",valid,"Returns the current map","Always returns","Releases both paths"⟩

def rule (op : Method) (rs : List Record) (key : Ty) :=
  keyed rs key (info op) (model op) (fun p q _ => op.read p q) (applies op)

def registry (rs : List Record) : Registry := fun name types =>
  match types, methods.find? (·.name == name) with
  | key::_, some op => some (rule op rs key)
  | _,_ => none

end Mutation

end ViveProofs.Libraries.Authored.Catalog.Ordered
