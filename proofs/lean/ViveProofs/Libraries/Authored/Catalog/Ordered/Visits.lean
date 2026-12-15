-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Authored.Catalog.Ordered.Shared
import ViveProofs.Libraries.BTree.Mutable.Cursor.Header

namespace ViveProofs.Libraries.Authored.Catalog.Ordered

open Vive.Core Reference Library BTree

namespace Visits

open BTree.Mutable.Cursor
open IndexedSort (ref)

structure Walk (plan : StructuralKeys.Plan) extends TreeAt plan where
  dir : UInt64
  path : Traversal.Tape
  cut : Nat
  ready : Traversal.Current v dir path cut

structure Visit (plan : StructuralKeys.Plan) extends Walk plan where
  rank : Nat
  live : rank < v.n

def Visit.item (x : Visit k) := ticket x.v x.dir x.path x.rank

structure WordKey (plan : StructuralKeys.Plan) extends Visit plan where
  scalar : UInt64
  key : v.key rank = .word scalar

structure Compared (plan : StructuralKeys.Plan) extends Visit plan where
  query : Value
  checked : v.projection.Ready query

structure Change (plan : StructuralKeys.Plan) extends Visit plan where
  value : Value

abbrev Source : Method → StructuralKeys.Plan → Type
  | .start _ => TreeAt
  | .seek _ => Ordered.Shared.Single
  | .next | .close => Walk
  | .key => Visit
  | .keyWord => WordKey
  | .cmp => Compared
  | .put => Change

def model : (op : Method) → Keyed.Model (Source op)
  | .start b => fun _ x =>
      let r := Range.dir b
      x.toBudget.spec (Start.args x.v r none)
        (openPost (Start.args x.v r) x.v r (Traversal.first r 0 x.v.n) x.policy x.z x.mem)
  | .seek b => fun _ x =>
      let e := x.bound.query b
      x.toBudget.spec (Seek.args e none) fun ok vals mem =>
        ∃ i, e.Cut i ∧ openPost (Seek.args e) x.v e.reverse i x.policy x.z x.mem ok vals mem
  | .next => fun _ x => x.toBudget.spec (Next.args x.v x.dir x.path none)
      (stepPost Next.args x.v x.dir x.path x.cut x.mem)
  | .key => fun _ x => x.toBudget.exact_ #[ref x.item,none] true #[ref x.item,ref (x.v.key x.rank)] x.mem
  | .keyWord => fun _ x => x.toBudget.exact_ #[some x.item,none] true #[some x.item,word x.scalar] x.mem
  | .cmp => fun _ x => x.toBudget.spec (Cmp.args x.v x.dir x.path x.rank x.query none)
      (Cmp.post x.v x.dir x.path x.rank x.query x.mem)
  | .put => fun _ x => x.toBudget.spec (Put.args x.v x.dir x.path x.rank x.value)
      (Put.post x.v x.dir x.path x.cut x.live x.value x.mem)
  | .close => fun _ x => x.toBudget.exact_ #[some (image x.v x.dir x.path),none] true #[none,some x.v.object]
      (release (path x.path) x.mem)

theorem applies (op : Method) (impl : op.Impl p q key) (x : Source op key) : (model op key x).run p q := by
  cases op with
  | start b => exact Start.worker impl x.tree
  | seek b =>
    let e := x.bound.query b
    have g : Seek.Layout p q x.v.projection (Range.dir b) := by rw [x.order];exact impl
    obtain ⟨i,pos⟩ := e.exists_cut
    obtain ⟨n,ok,vals,m,ran,proof⟩ := Seek.worker (pol:=x.policy) (m:=x.mem) e g pos x.tree
    exact ⟨n,ok,vals,m,ran,i,pos,proof⟩
  | next => exact Next.worker impl x.ready
  | key => exact x.toBudget.proved (Key.worker impl x.v x.dir x.path x.rank)
  | keyWord => exact x.toBudget.proved (KeyWord.worker impl x.v x.dir x.path x.key)
  | cmp =>
    have g : Cmp.Layout p q x.v.projection := by rw [x.order];exact impl
    exact Cmp.worker g x.live x.checked
  | put => exact Put.worker impl x.valid x.ready x.live x.value
  | close => exact x.toBudget.proved (Close.worker impl x.v x.dir x.path)

def info (op : Method) : Description :=
  let cursor := domain ++ " and a cursor path at an ordered cut"
  let visit := "A visit holding the original key, its vacant slot and the advanced cursor"
  let claim := "BTree.Mutable.Cursor."
  match op with
  | .start _ => ⟨claim ++ "Start.worker",domain,"Opens the cursor at the selected endpoint",
      "Path allocation is refused and returns the map","Preserves the map with an exact allocation receipt"⟩
  | .seek _ => ⟨claim ++ "Seek.worker",domain ++ " and a valid key bound",
      "Opens the cursor at the exact directional cut","Path allocation is refused and returns the map",
      "Preserves the query and map with an exact allocation receipt"⟩
  | .next => ⟨claim ++ "Next.worker",cursor,"Transfers the next value and returns a visit with its key and slot",
      "Exhaustion returns the original cursor","Preserves memory and the path allocation"⟩
  | .key => ⟨claim ++ "Key.worker",visit,"Borrows the original key","Always returns",keep⟩
  | .keyWord => ⟨claim ++ "KeyWord.worker",visit ++ " for a word key","Copies the original word key","Always returns",keep⟩
  | .cmp => ⟨claim ++ "Cmp.worker",visit ++ " and a valid query","Compares the resident key with the query",
      "Always returns","Preserves the visit, query and memory"⟩
  | .put => ⟨claim ++ "Put.worker",visit ++ " and a replacement value","Fills the original slot with the key and new value",
      "Always returns","Preserves the ordered shape, advanced path and memory"⟩
  | .close => ⟨claim ++ "Close.worker",cursor,"Returns the current map","Always returns","Releases the path"⟩

def rule (op : Method) (rs : List Record) (key : Ty) :=
  keyed rs key (info op) (model op) (fun p q k => op.read p q k) (applies op)

def registry (rs : List Record) : Registry := fun name types =>
  match types, methods.find? (·.name == name) with
  | key::_, some op => some (rule op rs (if op = .keyWord then .word else key))
  | _,_ => none

end Visits

end ViveProofs.Libraries.Authored.Catalog.Ordered
