-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Floating.Computation
import ViveProofs.Arithmetic.Floating.Machine
import ViveProofs.Renderer.Workers.Storage

/-!
# Correspondence between raw Core slots and C objects

A live numerical value is represented at its mapped C place with the
declared integer carrier and identical bits. Word arguments may include
the emitted widening cast. The representation invariant supplies all
source operands to the validated C expression, including a destination
used again as an operand.

A write to a distinct physical home preserves the correspondence of
the remaining slots. `Destination` specifies the required writable
object and carrier. `Separate` concerns different logical slots and
permits a write to the same slot that supplied an input.
`matched_exec` relates a parsed block to the platform’s permitted
result and the corresponding write or refusal.
-/

namespace ViveProofs.Renderer.Floating

open Vive.Core Native
open Vive.IEEE (Precision Raw)
open Vive.C.Scalar
open Vive.C.Floating (carrier)
open Native.ScalarC (Homes)
open Arithmetic.Floating (WordAt FloatAt write_some write_other)

abbrev lookup (addr : Address) (store : Store) := (State.enter [] store).lookup addr

def Represents (h : Homes) (addr : Address) (store : Store) (slots : Reference.Slots) :=
  ∀ i v n, slots[i]? = some (some v) → representation v = some n →
    ∃ place cell, h.place i = some place ∧ store (addr place) = some cell ∧
      cell.ty = n.ty ∧ cell.contents = some n.val

def Destination (h : Homes) (addr : Address) (store : Store) (i : Nat) (t : CType) :=
  ∃ place cell, h.place i = some place ∧ store (addr place) = some cell ∧ cell.ty = t ∧ cell.writable

def Separate (h : Homes) (addr : Address) (i : Nat) :=
  ∀ j x y, h.place i = some x → h.place j = some y → i ≠ j → addr x ≠ addr y

def install (addr : Address) (store : Store) (dst : Place) (v : Option Reference.Value) : Store :=
  match v.bind representation with
  | none => store
  | some n => put store (addr dst) ⟨n.ty, some n.val, true⟩

theorem Represents.load (rep : Represents h addr store slots) (stored : slots[i]? = some (some v))
    (encoded : representation v = some n) :
    ∃ place, h.place i = some place ∧ Eval (lookup addr store) (.load (.outer place)) n.ty n.val := by
  obtain ⟨place, cell, home, found, ty, bits⟩ := rep i v n stored encoded
  exact ⟨place, home, by simp [Eval, Expr.eval, lookup, State.lookup, State.enter, found, bits, ty]⟩

theorem Represents.word (rep : Represents h addr store slots) (atSlot : WordAt slots arg w) :
    wordAt h (lookup addr store) arg w := by
  have fits : CType.u64.Fits w.toNat := fits_carrier .binary64 w.toNat_lt
  cases arg with
  | lit =>
    cases atSlot
    exact ⟨_, rfl, eval_literal fits⟩
  | reg i =>
    obtain ⟨place, home, eval⟩ := rep.load atSlot (n := ⟨.u64, w.toNat⟩) rfl
    unfold wordAt
    simp only [Homes.arg, home]
    by_cases wide : h.widen i
    · simp only [wide, ↓reduceIte]; exact ⟨_, rfl, eval_cast_eq eval fits⟩
    · simp only [wide, Bool.false_eq_true, ↓reduceIte]; exact ⟨_, rfl, eval⟩

theorem integer_literal {get : Lookup} (live : Arithmetic.Floating.IntegerAt slots (.lit u) w) :
    integerAt h get (.lit u) w :=
  ⟨_,_,_,rfl,eval_literal (fits_carrier .binary64 u.toNat_lt),(intWord_nat u).trans (Except.ok.inj live)⟩

theorem integer_bits (live : Arithmetic.Floating.IntegerAt slots (.reg i) w) :
    ∃ v n, slots[i]? = some (some v) ∧ representation v = some n ∧ intWord n.val = w := by
  obtain ⟨v,got,bits⟩ := Workers.raw_read live
  cases v <;> try contradiction
  case word u =>
    cases bits
    exact ⟨_,_,got,rfl,intWord_nat _⟩
  case octet b =>
    cases bits
    exact ⟨_,_,got,rfl,by simpa using intWord_nat b.toUInt64⟩

theorem Represents.integer (rep : Represents h addr store slots) (live : Arithmetic.Floating.IntegerAt slots arg w) :
    integerAt h (lookup addr store) arg w := by
  cases arg with
  | lit => exact integer_literal live
  | reg i =>
    obtain ⟨v,n,got,encoded,bits⟩ := integer_bits live
    obtain ⟨place,home,eval⟩ := rep.load got encoded
    exact ⟨_,_,_,by simp [FloatingC.integerArg,FloatingC.load,home],eval,bits⟩

theorem Represents.float (rep : Represents h addr store slots) (atSlot : FloatAt slots p i x) :
    rawAt h (lookup addr store) p i x := by
  obtain ⟨place, home, eval⟩ := rep.load atSlot (n := ⟨carrier p, x.toNat⟩) rfl
  exact ⟨_, by simp [FloatingC.load, home], eval⟩

theorem Represents.inputs (rep : Represents h addr store slots) (input : Arithmetic.Floating.Inputs slots op pred) :
    Inputs h (lookup addr store) op pred := by
  cases input <;> constructor <;> first
    | exact rep.word (by assumption)
    | exact rep.integer (by assumption)
    | exact rep.float (by assumption)

theorem install_other (apart : addr dst ≠ i) (v : Option Reference.Value) : install addr store dst v i = store i := by
  unfold install
  cases v.bind representation <;> simp [put, apart]

theorem Represents.install (rep : Represents h addr store slots) (inside : dst < slots.size)
    (home : h.place dst = some place) (sep : Separate h addr dst) (v : Option Reference.Value) :
    Represents h addr (install addr store place v) (Arithmetic.Floating.write slots dst v) := by
  cases v with
  | none => exact rep
  | some val =>
    intro i datum n stored encoded
    by_cases same : dst = i
    · subst i
      rw [write_some slots inside] at stored
      cases stored
      exact ⟨place, ⟨n.ty, some n.val, true⟩, home, by simp [Floating.install, encoded, put], rfl, rfl⟩
    · rw [write_other slots same] at stored
      obtain ⟨other, cell, atSlot, found, ty, bits⟩ := rep i datum n stored encoded
      exact ⟨other, cell, atSlot, (install_other (sep i _ _ home atSlot same) _).trans found, ty, bits⟩

open Native.FloatingC (Match resultType)
variable {addr : Address} {store : Store} {block : Vive.C.Floating.Fragment} {h : Homes}

/-- The physical destination exists with the required carrier and is writable. -/
def Ready (h : Homes) (addr : Address) (store : Store) (dst : Nat) (op : ScalarInstr) :=
  ∃ t, resultType op = some t ∧ Destination h addr store dst t

def exit (addr : Address) (store : Store) (dst : Place) (yes no : String) (v : Option Reference.Value) : Exit :=
  ⟨if v.isSome then yes else no, install addr store dst v⟩

private theorem write (place : Place) (current : store (addr place) = some cell)
    (type_ : cell.ty = t) (writable : cell.writable) (repr : representation v = some ⟨t, n⟩) :
    (State.enter [] store).write addr (.outer place) n =
      some (State.enter [] (install addr store place (some v))) := by
  have fits : t.Fits n := representation_fits repr
  simp [State.write, State.enter, State.lookup, current, type_, writable, guard, convert_id fits, install, repr]

theorem Performs.exec (performed : Performs host (lookup addr store) block.rhs block.branch no t v)
    (target : store (addr block.dst) = some cell) (type_ : cell.ty = t) (writable : cell.writable) :
    block.exec host addr store = some (exit addr store block.dst block.next no v) := by
  cases performed with
  | refuse redirected =>
    simp [Vive.C.Floating.Fragment.exec, redirected, exit, install]
  | assign valid computed same =>
    have written := write _ target type_ writable same
    simp [Vive.C.Floating.Fragment.exec, valid, computed, written, exit]
    rfl

/-- The parsed C statement yields a value in the supplied profile and
    writes its representation at the destination on success. -/
theorem matched_exec (matched : Match h dst op yes no block) (model : Contract host choose)
    (inputs : Inputs h (lookup addr store) op pred) (ready : Ready h addr store dst op) :
    ∃ v, choose pred v ∧ block.exec host addr store = some (exit addr store block.dst yes no v) := by
  obtain ⟨target, rhs, branch, success⟩ := matched
  obtain ⟨t, result, place, cell, home, here, type_, writable⟩ := ready
  cases Option.some.inj (target.symm.trans home)
  obtain ⟨v, choice, evaluated⟩ := inputs.computes (no := no) model result rhs
  rw [branch] at evaluated
  exact ⟨v, choice, success ▸ evaluated.exec here type_ writable⟩

end ViveProofs.Renderer.Floating
