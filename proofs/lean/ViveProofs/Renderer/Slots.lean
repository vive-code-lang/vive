-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Arithmetic.Typed
import ViveProofs.Renderer.Checked

/-!
# Frame correspondence for rendered scalar C

Each readable integer slot has a physical object holding the same bit
pattern as the Core carrier. A successful assignment keeps this relation
provided that its destination is separate from other live integer slots.
The destination can itself be one of the operands.
-/

namespace ViveProofs.Renderer
open Vive.Core Native Reference Arithmetic
open Vive.C.Scalar

variable {h : ScalarC.Homes} {addr : Address} {store : Store} {slots : Slots}
variable {x y : Arg} {dst : Nat} {r : IntRep} {args : ScalarC.Operands}

/-- The integer objects corresponding to the live logical slots. -/
def Encodes (h : ScalarC.Homes) (addr : Address) (store : Store) (slots : Slots) : Prop :=
  ∀ i w, readInteger slots (.reg i) = .ok w →
    ∃ p ty n writable, h.place i = some p ∧ store (addr p) = some ⟨ty,some n,writable⟩ ∧ intWord n = w

def Apart (h : ScalarC.Homes) (addr : Address) (slots : Slots) (dst : Nat) (out : Place) : Prop :=
  ∀ i w p, readInteger slots (.reg i) = .ok w → i ≠ dst → h.place i = some p → addr out ≠ addr p

theorem operands (hargs : h.operands x y dst = some args) :
    h.arg x = some args.left ∧ h.arg y = some args.right ∧ h.place dst = some args.dst := by
  unfold ScalarC.Homes.operands at hargs
  cases left : h.arg x <;> simp [left] at hargs
  cases right : h.arg y <;> simp [right] at hargs
  cases output : h.place dst <;> simp [output] at hargs
  cases hargs
  exact ⟨rfl,rfl,rfl⟩

theorem intWord_nat (w : UInt64) : intWord w.toNat = w := by
  apply UInt64.toNat_inj.mp
  rw [encode_nat]
  have lt := w.toNat_lt
  omega

theorem word_range (w : UInt64) : 0 ≤ (w.toNat : Int) ∧ (w.toNat : Int) ≤ CType.u64.upper := by
  change 0 ≤ (w.toNat : Int) ∧ (w.toNat : Int) ≤ 2^64-1
  have lt := w.toNat_lt
  omega

theorem cast_bits {get : Lookup} (e : Eval get expr t v) (bits : intWord v = intWord n)
    (hn : InRange r n) : Eval get (.cast (.fixed r) expr) (.fixed r) n := by
  have eq : (CType.fixed r).convert v = n := by
    change represent r v = n
    rw [← decode_encode, bits, decode_exact _ _ hn]
  simpa only [eq] using eval_cast e (.fixed r)

theorem Encodes.operandIn (live : Encodes h addr store slots) (src : h.arg x = some expr)
    (get : readInteger slots x = .ok (intWord n)) (hn : InRange r n) (locals : List CType) :
    Eval ((State.enter locals store).lookup addr) (.cast (.fixed r) expr) (.fixed r) n := by
  cases x with
  | lit w =>
    cases Option.some.inj src
    refine cast_bits (eval_literal (word_range w)) ?_ hn
    rw [intWord_nat]
    exact Except.ok.inj get
  | reg i =>
    obtain ⟨p,ty,v,writable,place,cell,enc⟩ := live i _ get
    have read : Eval ((State.enter locals store).lookup addr) (.load (.outer p)) ty v := by
      simp [Eval, Expr.eval, State.lookup, initial, State.enter, cell]
    cases wide : h.widen i <;> simp [ScalarC.Homes.arg, place, wide] at src <;> subst expr
    · exact cast_bits read enc hn
    · refine cast_bits (eval_cast read .u64) ?_ hn
      rwa [u64_convert, intWord_nat]

theorem Encodes.operand (live : Encodes h addr store slots) (src : h.arg x = some expr)
    (get : readInteger slots x = .ok (intWord n)) (hn : InRange r n) :
    Eval ((initial store out).lookup addr) (.cast (.fixed r) expr) (.fixed r) n :=
  live.operandIn src get hn [.fixed out]

theorem Encodes.reads (live : Encodes h addr store slots) (hargs : h.operands x y dst = some args)
    (writes : Writable store addr args.dst op.dst.rep) (inputs : IntegerInputs slots op x y a b) :
    Reads store addr args op.src op.dst.rep a b := by
  obtain ⟨x,y,_⟩ := operands hargs
  exact ⟨live.operand x inputs.left inputs.ha, live.operand y inputs.right inputs.hb,writes⟩

theorem Encodes.writeType (live : Encodes h addr store slots) (home : h.place dst = some out)
    (apart : Apart h addr slots dst out) (fit : InRange d.rep n) (ty : CType) :
    Encodes h addr (put store (addr out) ⟨ty,some n,true⟩) (slots.set! dst (some (integerValue d (intWord n)))) := by
  intro i w read
  by_cases same : i = dst
  · subst i
    have inside : dst < slots.size := by
      by_cases lt : dst < slots.size
      · exact lt
      · simp [readInteger,liveAt,Array.set!_eq_setIfInBounds,Array.getElem?_setIfInBounds,lt,bind,Except.bind] at read
    have eq := read_stored (i := dst) (slots := slots.set! dst (some (integerValue d (intWord n)))) fit
      (by simp [Array.set!_eq_setIfInBounds,inside])
    exact ⟨out,ty,n,true,home,by simp [put],Except.ok.inj (eq.symm.trans read)⟩
  · simp only [readInteger,liveAt,Array.set!_eq_setIfInBounds,Array.getElem?_setIfInBounds_ne (Ne.symm same)] at read
    obtain ⟨p,ty,v,writable,loc,found,bits⟩ := live i w read
    exact ⟨p,ty,v,writable,loc,by simpa [put,apart i w p read same loc] using found,bits⟩

theorem Encodes.write (live : Encodes h addr store slots) (home : h.place dst = some out)
    (apart : Apart h addr slots dst out) (fit : InRange d.rep n) :
    Encodes h addr (written store addr out d.rep n) (slots.set! dst (some (integerValue d (intWord n)))) :=
  live.writeType home apart fit (.fixed d.rep)

end ViveProofs.Renderer
