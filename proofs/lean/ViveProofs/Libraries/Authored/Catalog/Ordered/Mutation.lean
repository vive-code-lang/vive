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

structure Walk (k : StructuralKeys.Plan) extends Position k where
  outside : Nat

structure Change (k : StructuralKeys.Plan) extends Walk k where
  rank : Nat
  live : rank < v.n
  value : Value

abbrev Source : Method → StructuralKeys.Plan → Type
  | .put | .key => Change
  | .all | .values | .entire => TreeAt
  | .lower | .upper => Ordered.Shared.Single
  | .between => Ordered.Shared.Full
  | .len => Position
  | .front | .back | .close => Walk

def begin_ (x : TreeAt k) := x.toBudget.spec (BTree.Mutable.Open.args x.v none)
  (BTree.Mutable.Open.post x.v x.policy x.mem (Traversal.needed x.v x.z))

def openOne (x : Ordered.Shared.Single k) (b : Bool) :=
  let e := Mutable.Open.Limits.one x.bound
  x.toBudget.spec (Mutable.Open.bounded e ⟨0,0⟩ none) fun ok vals mem =>
    ∃ i s, Range.Window (Range.One.low x.bound b) (Range.One.high x.bound b) i ∧
      ok = s.isSome ∧ vals = Mutable.Open.bounded e i s ∧
      Range.AcquiredBoth x.v i x.policy x.mem (Traversal.needed x.v x.z) s mem

def openBoth (x : Ordered.Shared.Full k) :=
  let e := Mutable.Open.Limits.both x.lo x.hi
  x.toBudget.spec (Mutable.Open.bounded e ⟨0,0⟩ none) fun ok vals mem =>
    ∃ i s, Range.Window (some x.lo) (some x.hi) i ∧ ok = s.isSome ∧ vals = Mutable.Open.bounded e i s ∧
      Range.Both.Receipt x.lo x.hi i x.policy x.mem (Traversal.needed x.v x.z) s mem

def step (x : Walk k) (b : Bool) :=
  x.toBudget.spec (args x.outside x.v x.cut x.paths) fun ok vals mem =>
    ∃ out, ok = Range.useful x.cut ∧ vals = nextOut x.outside x.v x.cut x.paths b out ∧ mem = x.mem ∧
      Range.Ready x.v (x.cut.next b) out ∧ Range.Shift.Update x.paths out x.cut b

def model : (op : Method) → Keyed.Model (Source op)
  | .all | .entire | .values => fun _ x => begin_ x
  | .lower => fun _ x => openOne x false
  | .upper => fun _ x => openOne x true
  | .between => fun _ x => openBoth x
  | .front => fun _ x => step x false
  | .back => fun _ x => step x true
  | .put => fun _ x =>
      let new := Entry.Replace.tree x.v x.rank x.live x.value
      x.toBudget.spec (putArgs x.outside x.v x.cut x.paths x.rank x.value) fun ok vals mem =>
        ok = true ∧ vals = putOut x.outside new x.cut x.paths ∧ mem = x.mem ∧ Range.Ready new x.cut x.paths ∧ BTree.Valid new
  | .close => fun _ x => x.toBudget.exact_ #[some (iterator x.outside x.v x.cut x.paths),none] true
      #[none,some x.v.object] (Close.after_ x.v x.cut x.paths x.mem)
  | .len => fun _ x =>
      let it := ref (iterator 0 x.v x.cut x.paths)
      x.toBudget.exact_ #[it,none] true #[it,reg x.cut.length] x.mem
  | .key => fun _ x =>
      let item := ref (ticketOf x.outside x.v x.cut x.paths x.rank)
      x.toBudget.exact_ #[item,none] true #[item,ref (x.v.key x.rank)] x.mem

theorem start (impl : BTree.Mutable.Open.Layout p q) (x : TreeAt k) : (begin_ x).run p q := by
  obtain ⟨n,s,mem,ran,receipt⟩ := BTree.Mutable.Open.worker (m:=x.mem) (pol:=x.policy) impl x.tree
  exact ⟨n,_,_,_,ran,s,rfl,rfl,receipt⟩

theorem one (impl : Mutable.Open.OneLayout p q k b) (x : Ordered.Shared.Single k) : (openOne x b).run p q := by
  have g : Mutable.Open.OneLayout p q x.v.projection b := by rw [x.order]; exact impl
  obtain ⟨i,w⟩ := Range.Window.choose (Range.One.low x.bound b) (Range.One.high x.bound b)
  obtain ⟨n,t,_,ran,spec⟩ := Mutable.Open.one (pol:=x.policy) (m:=x.mem) g x.bound x.tree w
  exact ⟨n,_,_,_,ran,i,t,w,rfl,rfl,spec⟩

theorem advance (impl : BTree.Mutable.Reader.Layout p q b) (x : Walk k) : (step x b).run p q := by
  obtain ⟨n,out,ran,ready_,shift⟩ := BTree.Mutable.Reader.worker (m:=x.mem) (pol:=x.policy) impl x.outside x.ready
  exact ⟨n,_,_,_,ran,out,rfl,rfl,rfl,ready_,shift⟩

theorem applies (op : Method) (impl : op.Impl p q key) (x : Source op key) : (model op key x).run p q := by
  cases op with
  | all | entire | values => exact start impl x
  | lower | upper => exact one impl x
  | between =>
    have g : Mutable.Open.BothLayout p q x.v.projection := by rw [x.order]; exact impl
    obtain ⟨i,w⟩ := Range.Window.choose (some x.lo) (some x.hi)
    obtain ⟨n,t,_,ran,spec⟩ := Mutable.Open.both (pol:=x.policy) (m:=x.mem) g x.lo x.hi x.tree w
    exact ⟨n,_,_,_,ran,i,t,w,rfl,rfl,spec⟩
  | front | back => exact advance impl x
  | put =>
    obtain ⟨n,ran⟩ := Put.worker (m:=x.mem) (pol:=x.policy) impl x.outside x.v x.live x.value x.cut x.paths
    exact ⟨n,_,_,_,ran,rfl,rfl,rfl,ready x.live x.value x.ready,Entry.Replace.valid x.live x.value x.valid⟩
  | close => exact x.toBudget.proved (Close.worker impl x.outside x.v x.cut x.paths)
  | len => exact x.toBudget.proved (BTree.Mutable.Length.worker impl x.v x.cut x.paths)
  | key => exact x.toBudget.proved (BTree.Mutable.Key.worker impl x.outside x.v x.cut x.paths x.rank)

def info (op : Method) : Description :=
  let valid := "A mutable iterator with ready paths and a count of unread and initially excluded residents"
  let opened := "Transfers the map and both paths for the eligible rank interval, with the initial map count"
  let denied := "Returns the original map and releases the first path on a second allocation denial"
  let frame := "Preserves the bound views and records each path allocation"
  let entry := "A ticket from a mutable iterator, holding the original key and vacant slot"
  let empty := "An exhausted iterator refuses and is returned intact"
  match op with
  | .all | .values | .entire => ⟨"BTree.Mutable.Open.worker",domain,
      "Transfers the map and both paths for the whole interval with its exact count",
      denied,"Staged path receipts"⟩
  | .lower | .upper => ⟨"BTree.Mutable.Open.one",domain ++ " and a valid needle",opened,denied,frame⟩
  | .between => ⟨"BTree.Mutable.Open.both",domain ++ " and valid needles",opened,
      denied ++ ". Invalid bounds on a nonempty tree refuse before either allocation",frame⟩
  | .front | .back => ⟨"BTree.Mutable.Reader.worker",valid,
      "Transfers the chosen endpoint payload and returns an entry ticket with the advanced paths",empty,"Preserves memory"⟩
  | .put => ⟨"BTree.Mutable.Put.worker",entry,"Restores the key and replacement at the original rank","Always returns",
      "Preserves ordered shape, remaining interval, path readiness and memory"⟩
  | .len => ⟨"BTree.Mutable.Length.worker","A full-map iterator with an exact remaining count","Returns the exact remaining count","Always returns",keep⟩
  | .key => ⟨"BTree.Mutable.Key.worker",entry,"Borrows the original key","Always returns",keep⟩
  | .close => ⟨"BTree.Mutable.Close.worker",valid,"Returns the current map","Always returns","Releases both paths"⟩

def rule (op : Method) (rs : List Record) (key : Ty) :=
  keyed rs key (info op) (model op) (fun p q pr => op.read p q pr) (applies op)

def registry (rs : List Record) : Registry := fun name types =>
  match types, methods.find? (·.name == name) with
  | key::_, some op => some (rule op rs key)
  | _,_ => none

end Mutation

end ViveProofs.Libraries.Authored.Catalog.Ordered
