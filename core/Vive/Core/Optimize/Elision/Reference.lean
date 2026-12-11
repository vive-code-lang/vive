-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Optimize.Elision.RuleProof
import Vive.Core.CopyBytes.Fields
import Vive.Core.Optimize.Loops.IncomingProof

namespace Vive.Core.Optimizer.Elision
open Reference
open Loops.Incoming (length bytes_length length_congr)

/-- The two kinds of resizable containers have no indexed access in this
    plan. Reserving their capacity cannot authorize a read of a live element.
    All indexed views (including borrowed slices) use their actual length. -/
def extent (s : Slots) (i : Nat) :=
  if s[i]?.join matches some (.buffer ..) | some (.indexed ..) then
    max (length s i) (2^64)
  else length s i

theorem extent_congr (eq : s[i]?.join = t[j]?.join) : extent s i = extent t j := by
  simp only [extent,eq,length_congr eq]

theorem length_le (s : Slots) (i : Nat) : length s i ≤ extent s i := by
  unfold extent; split <;> simp <;> omega

def values (s : Slots) : Values
  | .word i => Range.word s i
  | .size i => extent s i

theorem bounded (s : Slots) : Form.Ranges (values s) :=
  ⟨fun i => by simp only [values, Range.word]; have h := ((readArg s (.reg i)).toOption.getD 0).toNat_lt; omega,
   fun _ => Int.ofNat_nonneg _⟩

theorem operand (got : readArg s a = .ok w) : (Form.arg a).eval (values s) = ↑w.toNat := by
  cases a with
  | lit k => cases got; simp [Form.arg]
  | reg i => simp [Form.arg,values,Range.seen got]

theorem assigned {s : Slots} (h : i < s.size) (v : UInt64) :
    values (s.set! i (some (.word v))) (.word i) = ↑v.toNat := by
  simp [values,Range.word,readArg,liveAt,Array.set!_eq_setIfInBounds,h,pure,bind,Except.bind,Except.pure,Except.toOption]

namespace Rule

private theorem assign_lo (h : 0 ≤ req.eval s → f.eval s ≤ t x) : (lo x f req).valid s t := by
  simp only [valid,lo,Form.eval_plus,Form.eval_literal,Form.eval_term]
  intro ok
  have := h ok
  omega

private theorem assign_hi {k : Nat} (h : 0 ≤ req.eval s → (k:Int) * t x ≤ f.eval s) : (hi x f req k).valid s t := by
  simp only [valid,hi,Form.eval_plus,Form.eval_literal,Form.eval_term,Int.neg_mul,Int.zero_add]
  intro ok
  have := h ok
  omega

private theorem modular {z : Nat} (out : t (.word d) = (↑(z % 2^64 : Nat) : Int))
    (val : f.eval s = (z : Int)) : ∀ r ∈ add d f, r.valid s t := by
  intro r h
  rcases List.mem_cons.mp h with rfl|h
  · apply assign_hi; intro _
    rw [out,val]; omega
  · cases List.mem_singleton.mp h
    apply assign_lo
    simp only [Form.eval_plus,Form.eval_literal]
    rw [out,val]; omega

private theorem subtract (v : t (.word d) = ((x-y : UInt64).toNat : Int))
    (val : f.eval s = (x.toNat : Int) - y.toNat) :
    ∀ r ∈ [lo (.word d) f,hi (.word d) f f], r.valid s t := by
  intro r h
  rcases List.mem_cons.mp h with rfl|h
  · apply assign_lo; intro _
    rw [v,val,UInt64.toNat_sub]; have := x.toNat_lt; have := y.toNat_lt; omega
  · cases List.mem_singleton.mp h
    apply assign_hi; intro h
    rw [v,val,UInt64.toNat_sub]; rw [val] at h
    have := x.toNat_lt; have := y.toNat_lt; omega

private theorem divide (h : t (.word d) ≤ ((v / k : Nat) : Int))
    (val : f.eval s = (v:Int)) : (hi (.word d) f (scale := k)).valid s t := by
  apply assign_hi
  intro _
  rw [val]
  have le := Int.mul_le_mul_of_nonneg_left h (Int.ofNat_nonneg k)
  rw [← Int.natCast_mul] at le
  have := Nat.mul_div_le v k
  omega

private theorem arithmetic_ok (fn : Bin) (x y : Arg)
    (ra : readArg s x = .ok a) (rb : readArg s y = .ok b)
    (out : t (.word d) = ↑(fn.eval a b).toNat) :
    ∀ r ∈ arithmetic d x y fn, r.valid (values s) t := by
  have left := operand ra
  have right := operand rb
  cases fn <;> try solve | simp [arithmetic]
  case add =>
    apply modular (z := a.toNat+b.toNat)
    · simpa [IR.Bin.eval,UInt64.toNat_add] using out
    · simp [left,right]
  case band =>
    rw [arithmetic,List.forall_mem_cons,List.forall_mem_singleton]
    constructor <;> apply assign_hi <;> intro _ <;> simp [out,left,right,IR.Bin.eval,UInt64.toNat_and]
    · exact Nat.and_le_left
    · exact Nat.and_le_right
  case sub =>
    apply subtract out
    simp [left,right,Int.sub_eq_add_neg]
  case mul =>
    simp only [arithmetic]
    split <;> try solve | simp
    all_goals
      first | cases ra | cases rb
      apply modular (z := a.toNat*b.toNat)
      · simpa [IR.Bin.eval,UInt64.toNat_mul] using out
      · simp [left,right,Int.mul_comm]
  case shl =>
    cases y with
    | reg => exact fun _ h => by cases h
    | lit n =>
      cases rb
      apply modular (z := a.toNat * 2^(b.toNat%64))
      · simpa [IR.Bin.eval,UInt64.toNat_shiftLeft,UInt64.toNat_mod,Nat.mod_mod,Nat.shiftLeft_eq] using out
      · simp [left,Int.mul_comm]
  case shr =>
    cases y with
    | reg => exact fun _ h => by cases h
    | lit n =>
      cases rb
      intro r mem
      cases List.mem_singleton.mp mem
      apply divide (v := a.toNat) _ left
      simp only [out,IR.Bin.eval,UInt64.toNat_shiftRight,UInt64.toNat_mod,UInt64.reduceToNat,
        Nat.mod_mod,Nat.shiftRight_eq_div_pow,Int.le_refl]

private theorem compare_ok (f : Cmp) (ra : readArg s x = .ok a) (rb : readArg s y = .ok b) :
    ∀ r ∈ compare x y f (f.eval a b), r.valid (values s) t := by
  have used (a b : Arg) (gap : Nat) :
      (Form.arg a).eval (values s) + gap ≤ (Form.arg b).eval (values s) →
        (order a b gap).valid (values s) t := by
    simp [order,valid]; omega
  have left := operand ra
  have right := operand rb
  generalize h : f.eval a b = ok
  cases f <;> cases ok <;> simp only [compare] <;>
    simp [IR.Cmp.eval,UInt64.lt_iff_toNat_lt,UInt64.le_iff_toNat_le] at h
  case eq.false =>
    have differ : a.toNat ≠ b.toNat := by intro eq; exact h (UInt64.toNat_inj.mp eq)
    rw [List.forall_mem_cons,List.forall_mem_singleton]
    constructor <;> simp only [strict,order,valid,Form.eval_plus,Form.eval_literal,left,right] <;> omega
  case eq.true =>
    subst b
    rw [List.forall_mem_cons,List.forall_mem_singleton]
    exact ⟨used _ _ _ (by omega),used _ _ _ (by omega)⟩
  all_goals simp only [List.forall_mem_singleton]; apply used; omega

private theorem accessed {width : Nat} (read : readArg s i = .ok x) (inside : x.toNat + width ≤ length s v) :
    ({before := .within v i width} : Rule).valid (values s) t := by
  have := length_le s v
  simp only [valid,Form.within,Form.eval_literal,Form.eval_plus,Form.eval_term,operand read,values]
  omega

theorem instruction_sound (raw : runOp policy s mem op = .ok out) (shape : slots ≤ s.size) :
    ∀ r ∈ instruction slots op out.ok, r.valid (values s) (values out.slots) := by
  unfold instruction
  split
  · rename_i d arg
    split
    · rename_i success
      simp only [Bool.and_eq_true,decide_eq_true_eq] at success
      obtain ⟨v,read,fit⟩ := reserved raw success.1 (by omega)
      rw [List.forall_mem_singleton]
      apply assign_lo
      intro _
      rw [operand read]
      change ↑v.toNat ≤ (↑(extent out.slots d) : Int)
      have := v.toNat_lt
      unfold extent
      cases slot : out.slots[d]?.join with
      | none => rw [slot] at fit; contradiction
      | some value =>
        rw [slot] at fit
        cases value <;> try contradiction
        case owner =>
          simp only [length,readLength,liveAt,slot,bind,Except.bind,pure,Except.pure,Except.toOption,Option.getD_some]
          simpa using fit
        all_goals simp; omega
    · simp
  · rename_i d arg
    split
    · rename_i success
      simp only [Bool.and_eq_true,decide_eq_true_eq] at success
      obtain ⟨v,read,failed|⟨_,id,made⟩⟩ := alloc_frame raw
      · simp [success.1] at failed
      rw [List.forall_mem_singleton]
      apply assign_lo
      intro _
      rw [operand read,made]
      apply Int.le_trans _ (Int.ofNat_le.mpr (length_le _ _))
      simp only [length,readLength,liveAt_set_self (s := s) (i := d) (by omega)]
      simp [bind,Except.bind,pure,Except.pure,Except.toOption]
    · simp
  · rename_i d items
    split
    · rename_i success
      simp only [Bool.and_eq_true,decide_eq_true_eq] at success
      obtain ⟨id,cells,count,made⟩ := from_words_allocated raw success.1
      rw [List.forall_mem_singleton]
      apply assign_lo
      intro _
      rw [Form.eval_literal,made]
      apply Int.le_trans _ (Int.ofNat_le.mpr (length_le _ _))
      simp only [length,readLength,liveAt_set_self (s := s) (i := d) (by omega)]
      simp [bind,Except.bind,pure,Except.pure,Except.toOption,count]
    · simp
  · rename_i d x
    split
    · obtain ⟨v,read,done⟩ := Result.bind_ok raw
      cases done
      have equal := assigned (s := s) (i := d) (by omega) v
      rw [List.forall_mem_cons,List.forall_mem_singleton]
      exact ⟨assign_lo (by intro _; rw [operand read,equal]; omega),assign_hi (by intro _; rw [operand read,equal]; omega)⟩
    · simp
  · rename_i d x
    obtain ⟨v,read,done⟩ := Result.bind_ok raw
    cases done
    simp only [List.forall_mem_singleton]
    apply assign_hi
    have le := Range.set_word_le (s := s) d v.toUInt64
    have max : v.toUInt64.toNat ≤ v := Nat.mod_le ..
    have l := length_le s x
    simp only [length,read,Except.toOption,Option.getD_some] at l
    simp only [Form.eval_term,values]
    intro _; omega
  · rename_i fn d x y
    split
    · obtain ⟨l,a,more⟩ := Result.bind_ok raw
      obtain ⟨r,b,done⟩ := Result.bind_ok more
      cases done
      exact arithmetic_ok fn x y a b (assigned (by omega) _)
    · simp
  · rename_i q r x k
    split
    · rename_i valid
      simp only [Bool.and_eq_true,bne_iff_ne] at valid
      obtain ⟨v,read,more⟩ := Result.bind_ok raw
      obtain ⟨_,div,done⟩ := Result.bind_ok more
      cases div
      simp only [beq_iff_eq,valid.2,if_false] at done
      cases done
      simp only [List.forall_mem_singleton]
      apply divide _ (operand read)
      change (↑(Range.word _ q) : Int) ≤ ↑(v.toNat / k.toNat)
      rw [Range.word_eq (Range.set_other r _ q (by simp [valid.1]))]
      have := Range.set_word_le (s := s) q (v / k)
      rw [UInt64.toNat_div] at this
      exact Int.ofNat_le.mpr this
    · simp
  · obtain ⟨_,x,y,left,right,ok⟩ := Range.cmp_values raw
    rw [ok]; exact compare_ok _ left right
  · rename_i d owner i
    split <;> try simp
    rename_i ok
    obtain ⟨cells,view,more⟩ := Result.bind_ok raw
    obtain ⟨idx,read,done⟩ := Result.bind_ok more
    cases got : cells[idx.toNat]? with
    | none => simp [got,pure,Except.pure] at done; cases done; cases ok
    | some value =>
      have h : idx.toNat < cells.size := by
        by_cases inside : idx.toNat < cells.size
        · exact inside
        rw [getElem?_neg cells _ inside] at got
        contradiction
      apply accessed read
      simpa [length,readLength_of_readWords view,Except.toOption] using h
  · rename_i owner i val
    split <;> try simp
    rename_i ok
    obtain ⟨v,live,more⟩ := Result.bind_ok raw
    cases v <;> try cases more
    case owner epoch cells =>
      obtain ⟨idx,read,more⟩ := Result.bind_ok more
      obtain ⟨_,_,done⟩ := Result.bind_ok more
      dsimp only at done
      split at done
      · cases done; cases ok
      · apply accessed read
        simp only [length,readLength,live,pure,bind,Except.bind,Except.pure,Except.toOption,Option.getD_some]
        omega
  · rename_i d owner i layout
    split
    · rename_i ok
      obtain ⟨view,get,more⟩ := Result.bind_ok raw
      obtain ⟨idx,read,done⟩ := Result.bind_ok more
      dsimp only at done
      split at done
      · cases done; cases ok
      · cases done
        rw [List.forall_mem_cons,List.forall_mem_singleton]
        constructor
        · apply accessed read; rw [bytes_length get]; omega
        · apply assign_hi; intro _
          have := Range.set_word_le (s := s) d (view.wordAt mem idx.toNat layout)
          have fit := UInt64.le_iff_toNat_le.mp (CopyBytes.value_fits view mem idx.toNat layout)
          simp only [values,Form.eval_literal]; omega
    · simp
  · split <;> try simp
    rename_i ok
    obtain ⟨view,get,more⟩ := Result.bind_ok raw
    obtain ⟨idx,read,more⟩ := Result.bind_ok more
    obtain ⟨_,_,done⟩ := Result.bind_ok more
    dsimp only at done
    split at done
    · cases done; cases ok
    · rename_i fit
      simp at fit
      apply accessed read; rw [bytes_length get]; omega
  · split <;> try simp
    rename_i ok
    obtain ⟨v,live,more⟩ := Result.bind_ok raw
    cases v <;> try cases more
    case slice cells first stop =>
      obtain ⟨idx,read,done⟩ := Result.bind_ok more
      dsimp only at done
      split at done
      · cases done; cases ok
      · apply accessed read
        simp only [length,readLength,live,pure,bind,Except.bind,Except.pure,Except.toOption,Option.getD_some]
        omega
  · simp

end Rule
end Vive.Core.Optimizer.Elision
