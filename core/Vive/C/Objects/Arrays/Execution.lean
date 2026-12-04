-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Objects.Arrays.Syntax
import Vive.C.Objects.Locals.Address

namespace Vive.C.Objects.Arrays
open Machine (Loan Slots Frame)
open Locals (Piece)

def null : Loan := ⟨0,0,ByteArray.empty,0,0⟩

def Elements.fetch (e : Elements) (s : Slots) (outer : List Slots) : Option Loan := do
  match e.count with
  | some n =>
    let p ← e.source.locate s outer 0 (n*e.width)
    return {p with length := n}
  | none =>
    match ← s[e.source.slot]?.join with
    | .emptySlice => return null
    | .loan p =>
      let .inline data ← Machine.slot s outer p.depth p.slot | none
      guard (p.off+p.length*e.width ≤ data.size)
      return {p with captured := data}
    | _ => none

def narrow (p : Loan) (i n width : Nat) : Loan :=
  {p with off := p.off+i*width, length := n}

/-- The runtime stores a null pointer and length zero for an empty
    result, including a zero count at the end of the source. -/
def slice (p : Loan) (i n width : Nat) : Option Machine.Datum :=
  if i > p.length ∨ n > p.length-i then none
  else if n = 0 then some .emptySlice
  else some (.loan (narrow p i n width))

def item (p : Loan) (i width : Nat) := narrow p i 1 width

def piece (e : Elements) (pos val : Nat) : Piece :=
  ⟨val,pos,e.width,Storage.named e.element⟩

def exchange (e : Elements) (p : Loan) (s : Slots) (val : Nat) : Option Slots := do
  let old := Locals.copy (Storage.named e.element) p e.width
  let bytes ← (piece e p.off val).install s p.captured
  return (s.set! e.source.slot (some (.inline bytes))).set! val (some old)

def Action.eval (vars : Machine.Vars) (s : Slots) (outer : List Slots) (base : Machine.Bases) (m : Memory) : Action → Option Frame
  | .window dst e start count y n => do
    let p ← e.fetch s outer
    let env := Machine.env vars s base
    let i ← env.word start
    let len ← env.word count
    match slice p i.toNat len.toNat e.width with
    | none => return ⟨n,s,m⟩
    | some q => Locals.write s m dst q y
  | .item dst e idx y n => do
    let p ← e.fetch s outer
    let i ← (Machine.env vars s base).word idx
    if i.toNat < p.length then Locals.write s m dst (.loan (Arrays.item p i.toNat e.width)) y
    else return ⟨n,s,m⟩
  | .exchange e idx val y n => do
    let p ← e.fetch s outer
    let i ← (Machine.env vars s base).word idx
    if i.toNat < p.length then
      return ⟨y,← Arrays.exchange e (Arrays.item p i.toNat e.width) s val,m⟩
    else return ⟨n,s,m⟩

theorem Action.heap {b : Action} (h : b.eval vars s outer base m = some f) : f.heap = m := by
  cases b <;>
    obtain ⟨_,_,tail⟩ := Option.bind_eq_some.mp h <;>
    obtain ⟨_,_,tail⟩ := Option.bind_eq_some.mp tail
  case window =>
    obtain ⟨_,_,tail⟩ := Option.bind_eq_some.mp tail
    split at tail
    · cases tail; rfl
    · exact Locals.write_kept tail
  case item =>
    split at tail
    · exact Locals.write_kept tail
    · cases tail; rfl
  case exchange =>
    split at tail
    · obtain ⟨_,_,done⟩ := Option.bind_eq_some.mp tail; cases done; rfl
    · cases tail; rfl

end Vive.C.Objects.Arrays
