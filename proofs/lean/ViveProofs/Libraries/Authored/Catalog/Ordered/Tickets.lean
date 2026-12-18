-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Authored.Catalog.Ordered.SetAlgebra
import ViveProofs.Libraries.BTree.Entry.Header

namespace ViveProofs.Libraries.Authored.Catalog.Ordered

open Vive.Core Reference Library BTree

namespace Tickets

open BTree.Entry
open IndexedSort (ref)

structure Search (plan : StructuralKeys.Plan) extends TreeAt plan where
  needle : Needle v

structure Held (plan : StructuralKeys.Plan) extends TreeAt plan where
  rank : Nat
  inside : rank<v.n

structure Change (plan : StructuralKeys.Plan) extends Held plan where
  replacement : Value

structure Empty (plan : StructuralKeys.Plan) extends Search plan where
  node : Nat
  pos : Nat

abbrev Source : Method → StructuralKeys.Plan → Type
  | .occupied => Change
  | .occupiedKey => Held
  | .vacant | .vacantKey => Empty
  | _ => Search

def reply (keep : Bool) (x : Search k) :=
  x.toBudget.spec (Ticket.args x.needle) fun ok out mem =>
    ∃ position, ok = position.hit ∧ out = Ticket.result x.needle keep position ∧
      mem = (if keep then x.mem else Ticket.Ordinary.after_ x.needle position x.mem) ∧ position.valid x.needle

def model : (op : Method) → Keyed.Model (Source op)
  | .contains => fun _ x => x.toBudget.exact_ (Has.args x.needle none) true
      (Has.args x.needle (some (.word (Has.tag x.needle.rank.isSome)))) x.mem
  | .containsSet => fun _ x => x.toBudget.exact_ (Has.Set.args x.needle none) true
      (Has.Set.args x.needle (some (.word (Has.tag x.needle.rank.isSome)))) x.mem
  | .entry => fun _ x => reply false x
  | .recover => fun _ x => reply true x
  | .exchange => fun _ x => x.toBudget.spec (Ticket.Exchange.args x.needle) (Ticket.Exchange.post x.needle x.mem)
  | .occupied => fun _ x => x.toBudget.exact_ (Ticket.Occupied.args x.v x.rank x.replacement) true
      (Ticket.Occupied.result (Replace.tree x.v x.rank x.inside x.replacement)) x.mem
  | .occupiedKey => fun _ x =>
      let t := ref (Ticket.occupied x.v x.rank)
      x.toBudget.exact_ #[t,none] true #[t,ref (x.v.key x.rank)] x.mem
  | .vacantKey => fun _ x =>
      let t := ref (Ticket.vacant x.needle x.node x.pos)
      x.toBudget.exact_ #[t,none] true #[t,ref x.needle.needle] x.mem
  | .vacant => fun _ x => x.toBudget.exact_ (Ticket.Vacant.args x.needle x.node x.pos) true (Ticket.Vacant.result x.needle) x.mem

theorem applies (op : Method) (impl : op.Impl p q key) (x : Source op key) : (model op key x).run p q := by
  cases op with
  | contains =>
    have g : Has.Layout p q x.v.projection := by rw [x.order];exact impl
    exact x.toBudget.proved (Has.worker g x.needle x.valid)
  | containsSet =>
    have g : Has.Set.Layout p q x.v.projection := by rw [x.order];exact impl
    exact x.toBudget.proved (Has.Set.worker g x.needle x.valid)
  | entry =>
    have g : Ticket.Ordinary.Layout p q x.v.projection := by rw [x.order];exact impl
    obtain ⟨n,pos,ran,h⟩ := Ticket.Ordinary.worker (m:=x.mem) (pol:=x.policy) g x.needle x.valid
    exact ⟨n,_,_,_,ran,pos,rfl,rfl,rfl,h⟩
  | recover =>
    have g : Ticket.Layout p q x.v.projection := by rw [x.order];exact impl
    obtain ⟨n,pos,ran,h⟩ := Ticket.recover (m:=x.mem) (pol:=x.policy) g x.needle x.valid
    exact ⟨n,_,_,_,ran,pos,rfl,rfl,rfl,h⟩
  | exchange =>
    have g : Ticket.Exchange.Layout p q x.v.projection := by rw [x.order];exact impl
    exact Ticket.Exchange.worker g x.needle x.valid
  | occupied => exact x.toBudget.proved (Ticket.Occupied.worker impl x.v x.inside x.replacement)
  | occupiedKey => exact x.toBudget.proved (BTree.Field.worker impl (Ticket.occupied x.v x.rank) (x.v.key x.rank) rfl)
  | vacantKey => exact x.toBudget.proved (BTree.Field.worker impl (Ticket.vacant x.needle x.node x.pos) x.needle.needle rfl)
  | vacant => exact x.toBudget.proved (Ticket.Vacant.worker impl.down x.needle x.node x.pos)

def info (op : Method) : Description :=
  let needle := domain ++ " and a valid query"
  let vacant := "A miss gives a vacant ticket owning the original tree and candidate at its insertion point"
  let holding := "The occupied ticket keeps the original key and its cleared slot"
  let claim := "BTree.Entry.Ticket."
  match op with
  | .contains | .containsSet =>
    ⟨if op = .contains then "BTree.Entry.Has.worker" else "BTree.Entry.Has.Set.worker",needle,
     "Returns true iff a resident has the same order key","Always returns",keep⟩
  | .entry => ⟨claim ++ "Ordinary.worker",needle,"Returns the resident value and disposes of the candidate",vacant,holding⟩
  | .recover => ⟨claim ++ "recover",needle,"Returns the resident value and the original candidate",vacant,holding⟩
  | .exchange => ⟨claim ++ "Exchange.worker",needle,
      "Replaces the equal key in its original slot, preserves its value and returns the displaced key",vacant,
      "Preserves the ordered tree shape and memory without releasing either key"⟩
  | .occupied => ⟨claim ++ "Occupied.worker","An occupied ticket for an original resident and a fresh value",
      "Restores the original key with the replacement value into its own slot","Always returns","Preserves the complete ordered tree shape and memory"⟩
  | .occupiedKey => ⟨"BTree.Field.worker","An occupied ticket","Borrows the original key",total,"Preserves the ticket and memory"⟩
  | .vacantKey => ⟨"BTree.Field.worker","A vacant ticket","Borrows the candidate key",total,"Preserves the ticket and memory"⟩
  | .vacant => ⟨claim ++ "Vacant.worker","A vacant ticket","Returns the original tree and candidate","Always returns",keep⟩

def rule (op : Method) (rs : List Record) (key : Ty) :=
  keyed rs key (info op) (model op) (fun p q k => op.read p q k) (applies op)

def registry (rs : List Record) : Registry := fun name types =>
  match types, methods.find? (·.name == name) with
  | key::_, some op => some (rule op rs key)
  | _,_ => none

end Tickets

end ViveProofs.Libraries.Authored.Catalog.Ordered
