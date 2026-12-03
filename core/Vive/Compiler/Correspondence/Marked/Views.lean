-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Marked.Value

/-! Exact temporary views used as arguments of owning calls. A borrow
refers to the live owner. A child byte view keeps its parent region and
offset, with the empty-window convention of the reference machine. -/
namespace Vive.Compiler.Correspondence.Marked
open Core Reference

theorem Agrees.length {size : Nat} (agree : Agrees env regs s) (value : readLength s i = .ok size) :
    Atom.value env (.length regs[i]!) = some (.word size.toUInt64) := by
  obtain ⟨v, live, length⟩ := Result.bind_ok value
  have same : readLength #[some v] 0 = .ok size := by
    simp only [readLength, show liveAt #[some v] 0 = .ok v from rfl, bind, Except.bind]
    exact length
  simp [Atom.value, agree.live live, same, Except.toOption]

theorem Agrees.borrow (agree : Agrees env regs s) (value : readPlace s i ⟨false,[]⟩ = .ok owner) :
    Atom.value env (.reference regs[i]!) = some (.reference owner) := by
  obtain ⟨_, root, same⟩ := Result.bind_ok value
  obtain ⟨_, live, returned⟩ := Result.bind_ok root
  cases returned
  cases same
  simp [Atom.value, agree.live live]

theorem Agrees.deref (agree : Agrees env regs s) (value : readPlace s i ⟨true,[]⟩ = .ok owner) :
    Atom.value env (.deref regs[i]!) = some owner := by
  obtain ⟨_, root, same⟩ := Result.bind_ok value
  obtain ⟨v, live, returned⟩ := Result.bind_ok root
  cases v <;> try contradiction
  cases returned
  cases same
  simp [Atom.value, agree.live live]

theorem Agrees.select (agree : Agrees env regs s) (ran : runOp policy s m (.select fn dst a b y n) = .ok out) :
    ∃ bit, (Test.mk fn (regs.read a) (regs.read b)).value env = some bit ∧ out.ok = true ∧
      Agrees env (regs.set! dst (regs.read (if bit then y else n))) out.slots := by
  obtain ⟨x,left,rest⟩ := Result.bind_ok ran
  obtain ⟨z,right,rest⟩ := Result.bind_ok rest
  obtain ⟨w,value,done⟩ := Result.bind_ok rest
  cases done
  exact ⟨fn.eval x z, by simp [Test.value,Atom.word?,agree.read left,agree.read right],
    rfl,agree.put (agree.read value) dst⟩

def Test.present (value : Atom) := Test.mk .eq (.present value) (.literal 1)

theorem Test.present_value (atom : Atom) :
    (Test.present atom).value env = some (atom.value env).isSome := by
  cases hit : atom.value env <;> simp [present, value, Atom.word?, Atom.value, hit, IR.Cmp.eval]

private theorem Agrees.bytes (agree : Agrees env regs s) (value : readByteView s i = .ok view) :
    Atom.value env regs[i]! = some (.byteView view) := by
  obtain ⟨v, live, bytes⟩ := Result.bind_ok value
  cases v <;> try contradiction
  cases bytes
  exact agree.live live

def Registers.child (regs : Registers) (src : Nat) (start count : Arg) :=
  Atom.window regs[src]! (regs.read start) (regs.read count)

theorem Agrees.window {start : Arg} (agree : Agrees env regs s)
    (ran : runOp policy s m (.openWindow ⟨dst,src,start,count,none⟩) = .ok out) :
    let child := regs.child src start count
    (Test.present child).value env = some out.ok ∧
      Agrees env (if out.ok then regs.set! dst child else regs) out.slots := by
  obtain ⟨v, bytes, past⟩ := Result.bind_ok ran
  obtain ⟨w, size, past⟩ := Result.bind_ok past
  obtain ⟨p, first, result⟩ := Result.bind_ok past
  obtain ⟨x, read, eq⟩ := Result.bind_ok first
  cases eq
  have val : (regs.child src start count).value env = (v.window x.toNat w.toNat).map Value.byteView := by
    simp [Registers.child, Atom.value, agree.bytes bytes, agree.read read, agree.read size]
    cases v.window x.toNat w.toNat <;> rfl
  dsimp only
  rw [Test.present_value, val]
  cases h : v.window x.toNat w.toNat <;> simp [h, pure, Except.pure] at result <;> cases result
  · exact ⟨rfl,agree⟩
  · exact ⟨rfl,agree.put (by simp [val,h]) dst⟩

/-- After the source endpoint checks, the child identifies precisely
the interval from the first offset through the exclusive stop. -/
theorem Atom.window_value (parent : Atom.value env p = some (.byteView v))
    (first : Atom.value env lo = some (.word a)) (last : Atom.value env hi = some (.word b))
    (ordered : a ≤ b) (within : b.toNat ≤ v.length) :
    Atom.value env (.window p lo (.apply .sub hi lo)) =
      some (.byteView ⟨v.region, if a = b then v.start else v.start + a.toNat, b.toNat - a.toNat⟩) := by
  have aFit := UInt64.toNat_lt a
  have bFit := UInt64.toNat_lt b
  have ord := UInt64.le_iff_toNat_le.mp ordered
  have width : (b-a).toNat = b.toNat - a.toNat := by rw [UInt64.toNat_sub]; omega
  have end_ : a.toNat + (b.toNat - a.toNat) ≤ v.length := by omega
  have empty : b.toNat - a.toNat = 0 ↔ a = b := by rw [← UInt64.toNat_inj]; omega
  simp [Atom.value, Atom.apply_value, first, last, parent, IR.Bin.eval, ByteView.window, width, Nat.not_lt.mpr end_, empty]

end Vive.Compiler.Correspondence.Marked
