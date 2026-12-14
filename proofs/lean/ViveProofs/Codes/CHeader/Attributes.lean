-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Codes.CHeader.Arguments
import ViveProofs.CodeColumns.Values

namespace ViveProofs.Codes.CHeader

open Vive.Source (Line)
open Vive.Surface.Frame (Codes)
open Vive.Surface.Frame.CodeColumns (Column Encoding cell)
open ViveProofs.CodeColumns (Unsigned Literal encoded cell_iff)

/-- Meaning of a source attribute under its file's visible code families. -/
def Attribute (codes : Codes) (c : Column) (raw : String) (arg : Argument) :=
  match c.encoding with
  | .unsigned w => ∃ n, Unsigned codes w raw n ∧ n < 2^w.bits ∧ Argument.number n = arg
  | .bytes => ∃ bs, Grammar.ByteCells.Literal raw bs ∧ Argument.bytes bs = arg
  | .floating p => Literal raw ∧ Argument.floating p (encoded p raw) = arg

private def payload (enc : Encoding) (txt : String) : Option Argument :=
  match enc with
  | .unsigned _ => txt.toNat?.map Argument.number
  | .bytes => (Text.Hex.decode txt.toList).map Argument.bytes
  | .floating p => txt.toNat?.map (fun n => .floating p (BitVec.ofNat p.width n))

def attribute? (codes : Codes) (site : Line) (c : Column) (raw : String) :=
  (cell codes site c raw).toOption.bind (payload c.encoding)

private theorem natural (n : Nat) : (toString n).toNat? = some n := ((Text.Fields.digits_iff n).mpr rfl).parse

private theorem some_of_ok {x : Except α β} : x.toOption = some v ↔ x = .ok v := by
  cases x <;> simp [Except.toOption]

theorem attribute_iff : attribute? codes site c raw = some arg ↔ Attribute codes c raw arg := by
  simp only [attribute?,Option.bind_eq_some,some_of_ok,cell_iff]
  rcases c with ⟨name,field,enc⟩
  simp only [CodeColumns.Meaning,Attribute]
  cases enc with
  | bytes =>
    have val (bs : List UInt8) : payload .bytes (Text.Hex.encode bs) = some (.bytes bs) := by
      rw [payload,Text.Hex.roundtrip]; rfl
    constructor
    · rintro ⟨_,⟨bs,lit,rfl⟩,pick⟩
      exact ⟨bs,lit,Option.some.inj ((val bs).symm.trans pick)⟩
    · rintro ⟨bs,lit,rfl⟩
      exact ⟨_,⟨bs,lit,rfl⟩,val bs⟩
  | unsigned w =>
    have val (n : Nat) : payload (.unsigned w) (toString n) = some (.number n) := by simp [payload,natural]
    constructor
    · rintro ⟨_,⟨n,lit,fit,rfl⟩,pick⟩
      exact ⟨n,lit,fit,Option.some.inj ((val n).symm.trans pick)⟩
    · rintro ⟨n,lit,fit,rfl⟩
      exact ⟨_,⟨n,lit,fit,rfl⟩,val n⟩
  | floating p =>
    have val : payload (.floating p) (toString (encoded p raw).toNat) = some (.floating p (encoded p raw)) := by
      simp [payload,natural]
    constructor
    · rintro ⟨_,⟨lit,rfl⟩,pick⟩
      exact ⟨lit,Option.some.inj (val.symm.trans pick)⟩
    · rintro ⟨lit,rfl⟩
      exact ⟨_,⟨lit,rfl⟩,val⟩

inductive Attributes (codes : Codes) : List Column → List String → List Argument → Prop
  | empty : Attributes codes [] [] []
  | cons (item : Attribute codes c raw arg) (tail : Attributes codes cs cells args) :
      Attributes codes (c::cs) (raw::cells) (arg::args)

def attributes? (codes : Codes) (site : Line) : List Column → List String → Option (List Argument)
  | [],[] => some []
  | c::cs,v::vs => do
    let item ← attribute? codes site c v
    return item :: (← attributes? codes site cs vs)
  | _,_ => none

theorem attributes_iff : attributes? codes site cols cells = some args ↔ Attributes codes cols cells args := by
  constructor
  · induction cols generalizing cells args with
    | nil =>
      cases cells <;> simp only [attributes?,Option.some.injEq]
      · rintro rfl; exact .empty
      · intro h; contradiction
    | cons c cs ih =>
      cases cells with
      | nil => intro h; contradiction
      | cons x xs =>
        simp only [attributes?,bind,Option.bind_eq_some,attribute_iff,ih]
        rintro ⟨arg,h,rest,more,eq⟩
        cases Option.some.inj eq
        exact .cons h (ih more)
  · intro h
    induction h with
    | empty => rfl
    | cons item _ ih => simp [attributes?,attribute_iff.mpr item,ih]

theorem Attributes.get {j : Nat} (h : Attributes codes cols cells args) (field : cols[j]? = some c) :
    ∃ raw arg, cells[j]? = some raw ∧ args[j]? = some arg ∧ Attribute codes c raw arg := by
  induction h generalizing j with
  | empty => contradiction
  | cons first more ih =>
    cases j with
    | zero =>
      cases Option.some.inj field
      exact ⟨_,_,rfl,rfl,first⟩
    | succ j => exact ih field

end ViveProofs.Codes.CHeader
