-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.Measured
import Vive.Compiler.Correspondence.Lexical.EmptyViews
import Vive.Compiler.Correspondence.Lexical.Lengths

/-! Boundaries of a borrowed region are absolute offsets into its
    lexical root. Consecutive splits add relative offsets. At an
    empty boundary either parent base represents the same view. -/
namespace Vive.Compiler.Correspondence.Lexical
open Core Core.IR Core.Reference
namespace Subregion

theorem Piece.window (p : Piece b child lo hi) :
    ∃ c, b.window lo (hi-lo) = some c ∧ Borrow.Equivalent (.bytes c) (.bytes child) := by
  have ord := p.order
  have lim := p.limit
  have size := p.size
  unfold ByteView.window
  rw [if_neg (by omega)]
  refine ⟨_,rfl,?_⟩
  by_cases same : lo = hi
  · subst hi; exact .empty (by simp) (by omega)
  have start := p.start (by omega)
  have reg := p.region
  rcases child with ⟨r,i,n⟩
  dsimp only at reg start size
  subst r; subst i; subst n
  simp [show hi-lo ≠ 0 by omega]; exact .same

def advance (a b : Term) : Term :=
  if a = .lit 0 then b else if b = .lit 0 then a else
  match b with
  | .bin .sub x y => if y = a then x else .binary .add a b
  | _ => .binary .add a b

private theorem cancel (x y : UInt64) : y = x + (y - x) := by
  have := x.toNat_lt
  have := y.toNat_lt
  apply UInt64.toNat_inj.mp
  simp only [UInt64.toNat_add,UInt64.toNat_sub]
  omega

theorem advance_eq (a b : Term) : (advance a b).eval v = a.eval v + b.eval v := by
  unfold advance
  split <;> rename_i h
  · simp [h,Term.eval]
  split <;> rename_i h
  · simp [h,Term.eval]
  split
  · split
    · rename_i eq
      simp only [Term.eval,Bin.eval,eq]
      exact cancel ..
    · simp [Bin.eval]
  · simp [Bin.eval]

theorem advance_nat (a b : Term) (bound : (a.eval v).toNat + (b.eval v).toNat < 2^64) :
    ((advance a b).eval v).toNat = (a.eval v).toNat + (b.eval v).toNat := by
  simp only [advance_eq,UInt64.toNat_add,Nat.mod_eq_of_lt bound]

structure Part where
  name : String
  lo : Term
  hi : Term

def Part.width (p : Part) := Term.binary .sub p.hi p.lo

def Part.holds (p : Part) (v : Valuation) (slot : Option (Option Value)) :=
  ∃ root child, v.roots p.name = some (.bytes root) ∧ Basis root child (p.lo.eval v).toNat (p.hi.eval v).toNat ∧
    slot = some (some (.byteView child))

theorem width_eq {p : Part} (basis : Basis root b (p.lo.eval v).toNat (p.hi.eval v).toNat) :
    p.width.eval v = b.length.toUInt64 := by
  apply UInt64.toNat_inj.mp
  exact (interval_count _ _ basis.order).trans basis.extent.symm

def extent (s : State) (src : Nat) :
    Result {p : Part // ∀ {v slots n}, s.Valid v slots n → p.holds v slots[src]?} :=
  match h : s.bank src with
  | .borrow root .bytes => do
    let ⟨size,measured⟩ ← s.length root
    return ⟨⟨root,.lit 0,size⟩,fun valid => by
      have got := valid.bank src
      rw [h] at got
      obtain ⟨x,see,k,loc⟩ := got
      cases x with
      | words _ => cases k
      | bytes b =>
        refine ⟨b,b,see,?_,loc⟩
        rw [measured valid see]
        exact initial b⟩
  | .piece root lo hi =>
    .ok ⟨⟨root,lo,hi⟩,fun valid => by
      have got := valid.bank src
      rw [h] at got
      obtain ⟨b,c,see,part,loc⟩ := got
      exact ⟨b,c,see,part.toBasis,loc⟩⟩
  | _ => .error "expected a measured byte region"

def present (s : State) (name : String) (src : Nat) (x y : Term) :
    Result (PLift (∀ {v slots n}, s.Valid v slots n → ∃ base child, v.roots name = some (.bytes base) ∧
      Piece base child (x.eval v).toNat (y.eval v).toNat ∧ slots[src]? = some (some (.byteView child)))) := do
  match h : s.bank src with
  | .piece root lo hi =>
    if same : name = root then
      let a ← s.same x lo
      let b ← s.same y hi
      return ⟨fun {v} _ _ valid => by
        have got := valid.bank src
        rw [h] at got
        rw [same,a.down v valid.facts,b.down v valid.facts]
        exact got⟩
    throw s!"expected a partition of '{name}', found '{root}'"
  | _ => throw s!"expected a partition of '{name}'"

end Subregion

end Vive.Compiler.Correspondence.Lexical
