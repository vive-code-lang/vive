-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Primitive.Eval

/-! A checked read observes a storage value and an index. Reproducing
both operands in another frame gives the same refusal or result, which
can be installed in a different destination. -/

namespace Vive.Compiler.Optimization.InlineAccess
open Core Reference

def load (fmt : Option ByteLayout) (src : Nat) (index : Arg) (dst : Nat) : Op :=
  match fmt with
  | none => .load dst src index
  | some b => .byteLoad dst src index b

def result (s : Slots) (m : Memory) (dst : Nat) : Option UInt64 → Effect
  | some v => ⟨true,s.set! dst (some (.word v)),m⟩
  | none => ⟨false,s,m⟩

def Reads (policy : RunPolicy) (m : Memory) (fmt : Option ByteLayout) (view : Value) (ix : UInt64) (value : Option UInt64) :=
  ∀ {t j a dst}, liveAt t j = .ok view → readArg t a = .ok ix → runOp policy t m (load fmt j a dst) = .ok (result t m dst value)

private theorem words (view : readWords s src = .ok buf) (at_ : readArg s a = .ok k) :
    runOp policy s m (.load dst src a) = .ok (result s m dst buf[k.toNat]?) := by
  simp only [runOp,view,at_,bind,Except.bind,pure,Except.pure]
  cases buf[k.toNat]? <;> rfl

private theorem bytes (view : readByteView s src = .ok buf) (at_ : readArg s a = .ok k) :
    runOp policy s m (.byteLoad dst src a fmt) = .ok (result s m dst
      (if k.toNat + fmt.bytes > buf.length then none else some (buf.wordAt m k.toNat fmt))) := by
  simp only [runOp,view,at_,bind,Except.bind,pure,Except.pure]
  split <;> rfl

theorem sample (raw : runOp policy s m (load fmt src a dst) = .ok out) :
    ∃ v ix val, liveAt s src = .ok v ∧ readArg s a = .ok ix ∧
      out = result s m dst val ∧ Reads policy m fmt v ix val := by
  cases fmt
  all_goals
    obtain ⟨data,read,more⟩ := Result.bind_ok raw
    obtain ⟨ix,offset,_⟩ := Result.bind_ok more
    obtain ⟨v,valid,converted⟩ := Result.bind_ok read
  · refine ⟨v,ix,_,valid,offset,Except.ok.inj (raw.symm.trans (words read offset)),?_⟩
    intro t j b d at_ index
    apply words (buf := data) _ index
    simp only [readWords,at_,bind,Except.bind]
    exact converted
  · refine ⟨v,ix,_,valid,offset,Except.ok.inj (raw.symm.trans (bytes read offset)),?_⟩
    intro t j b d at_ index
    apply bytes (buf := data) _ index
    simp only [readByteView,at_,bind,Except.bind]
    exact converted

end Vive.Compiler.Optimization.InlineAccess
