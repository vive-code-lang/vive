-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Framed.Indexed.Edits.Model
import Vive.Core.Reference.FrameOccupancy.Projection

/-! The shape of a resident edit. Each field has its declared
    ordinal and arity. A subscript can stop the edit, identifying
    the suffix following the first absent element. -/
namespace Vive.Compiler.Correspondence.Framed.Indexed.Edits.Workers
open Core Reference
open FrameOccupancy.Composition (layout Shaped)

abbrev Numbers := Nat → UInt64

def Numbers.value (u : Numbers) : Arg → UInt64 | .lit n => n | .reg i => u i

inductive Hop where
  | field (size index : Nat)
  | cell (arg : Arg) (sparse : Bool := false)
  deriving DecidableEq

def Hop.position (u : Numbers) : Hop → Nat
  | .field _ j => j
  | .cell arg _ => (u.value arg).toNat

abbrev Path := List Hop
def ords (u : Numbers) (path : Path) := path.map (Hop.position u)

def branches : Path → List (Option Nat)
  | [] => [none]
  | .field .. :: rest => branches rest
  | .cell .. :: rest => some rest.length :: branches rest

/-- A sparse take needs a positive count on a hit so putting
    the resident back restores the original count. -/
inductive Storage : Bool → Reference.Value → Prop
  | array : Storage false (.record xs)
  | buffer : Storage false (.buffer cap xs)
  | slots {xs : Array (Option Reference.Value)} (count : ∀ i : Nat, xs[i]?.join.isSome → 0 < n) : Storage true (.indexed n xs)

inductive Fits (u : Numbers) (miss : Option Nat) : Path → Reference.Value → Prop
  | leaf (ok : miss = none) : Fits u miss [] v
  | field (pos : fields[i]? = some x) (tail_ : Fits u miss path x) :
      Fits u miss (.field fields.length i :: path) (.record fields)
  | hit (table : Storage sparse v) (pos : cell? v (u.value arg).toNat = some x) (tail_ : Fits u miss path x) :
      Fits u miss (.cell arg sparse :: path) v
  | absent (table : Storage sparse v) (pos : cell? v (u.value arg).toNat = none) (failure : miss = some path.length) :
      Fits u miss (.cell arg sparse :: path) v

inductive Shape (rs : List Record) : Ty → Path → Ty → Prop
  | leaf : Shape rs t [] t
  | field (prod : layout rs ty = .product ts) (pick : ts[i]? = some t) (rest : Shape rs t path leaf_) :
      Shape rs ty (.field ts.length i :: path) leaf_
  | array (rest : Shape rs t path leaf_) : Shape rs (.array n t) (.cell arg :: path) leaf_
  | buffer (rest : Shape rs t path leaf_) : Shape rs (.buf t) (.cell arg :: path) leaf_
  | slots (rest : Shape rs t path leaf_) : Shape rs (.slots t) (.cell arg true :: path) leaf_

theorem Fits.branch {path : Path} (ok : Fits u miss path v) : miss ∈ branches path := by
  induction ok with
  | leaf done => simp [branches,done]
  | field _ _ ih => exact ih
  | hit _ _ _ ih => exact .tail _ ih
  | absent _ _ fail => simp [branches,fail]

theorem Fits.shorter {path : Path} (ok : Fits u miss path v) : ∀ i, miss = some i → i < path.length := by
  induction ok with
  | leaf done => simp [done]
  | field _ _ ih | hit _ _ _ ih => exact fun i found => Nat.lt_succ_of_lt (ih i found)
  | absent _ _ fail => intro i found; cases Option.some.inj (found.symm.trans fail); simp

theorem Shape.classify [Resources] {u : Numbers} (h : Shape rs ty path leaf_) (type_ : Shaped rs (layout rs ty) v) :
    ∃ miss, Fits u miss path v := by
  induction h generalizing v with
  | leaf => exact ⟨none,.leaf rfl⟩
  | @field ty ts i elem rest t prod hit _ ih =>
    rw [prod] at type_
    cases type_ with
    | @product _ vs size fields =>
      have bound : i < vs.length := size ▸ (List.getElem?_eq_some_iff.mp hit).1
      have pos := List.getElem?_eq_getElem bound
      obtain ⟨_,found⟩ := ih ((Shaped.product size fields).field hit pos)
      rw [size]
      exact ⟨_,.field pos found⟩
  | @array elem rest t n arg _ ih =>
    change Shaped rs (.product (List.replicate n elem)) v at type_
    cases type_ with
    | @product _ vs size fields =>
      cases pos : vs[(u.value arg).toNat]? with
      | none => exact ⟨_,.absent .array pos rfl⟩
      | some x =>
        have bound := (List.getElem?_eq_some_iff.mp pos).1
        have hit : (List.replicate n elem)[(u.value arg).toNat]? = some elem := by
          rw [←size,List.length_replicate] at bound
          simp [bound]
        obtain ⟨_,found⟩ := ih ((Shaped.product size fields).field hit pos)
        exact ⟨_,.hit .array pos found⟩
  | @buffer elem rest t arg _ ih =>
    change Shaped rs (.buffer elem) v at type_
    cases type_ with
    | @buffer cells _ cap each =>
      cases pos : cells[(u.value arg).toNat]? with
      | none => exact ⟨_,.absent .buffer pos rfl⟩
      | some x =>
        obtain ⟨_,found⟩ := ih (each _ (Array.mem_of_getElem? pos))
        exact ⟨_,.hit .buffer pos found⟩
  | @slots elem rest t arg _ ih =>
    change Shaped rs (.indexed elem) v at type_
    cases type_ with
    | @indexed cells _ n each count =>
      have table : Storage true (.indexed n cells) := .slots fun i hit => by
        obtain ⟨_,get⟩ := Option.isSome_iff_exists.mp hit
        have := occupiedCells.removed get
        omega
      cases pos : cells[(u.value arg).toNat]?.join with
      | none => exact ⟨_,.absent table pos rfl⟩
      | some x =>
        obtain ⟨_,found⟩ := ih (each _ (Array.mem_of_getElem? (occupiedCells.full pos)))
        exact ⟨_,.hit table pos found⟩

end Vive.Compiler.Correspondence.Framed.Indexed.Edits.Workers
