-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Marked.Value

/-! A checked division writes its quotient and remainder together. -/
namespace Vive.Compiler.Correspondence.Marked
open Core Reference

def Test.nonzero (a : Atom) := Test.mk .lt (.literal 0) a

def Registers.divmod (r : Registers) (q rem : Nat) (lhs rhs : Arg) :=
  let x := r.read lhs
  let y := r.read rhs
  (r.set! q (.division false x y)).set! rem (.division true x y)

theorem Agrees.divmod (agree : Agrees env regs s) (ran : runOp policy s m (.divmod q rem lhs rhs) = .ok out) :
    (Test.nonzero (regs.read rhs)).value env = some out.ok ∧
    Agrees env (if out.ok then regs.divmod q rem lhs rhs else regs) out.slots := by
  obtain ⟨x,l,rest⟩ := Result.bind_ok ran
  obtain ⟨y,r,done⟩ := Result.bind_ok rest
  have a := agree.read l
  have b := agree.read r
  by_cases zero : y = 0
  · simp [zero,pure,Except.pure] at done
    cases done
    exact ⟨by simp [Test.nonzero,Test.value,Atom.word?,Atom.value,b,IR.Cmp.eval,zero],agree⟩
  · simp [zero,pure,Except.pure] at done
    cases done
    have pos : 0 < y := by
      rw [UInt64.lt_iff_toNat_lt]
      change 0 < y.toNat
      exact Nat.pos_of_ne_zero (fun h => zero (UInt64.toNat_inj.mp h))
    have quotient : (Atom.division false (regs.read lhs) (regs.read rhs)).value env = some (.word (x / y)) := by
      simp [Atom.value,a,b,zero]
    have rem_ : (Atom.division true (regs.read lhs) (regs.read rhs)).value env = some (.word (x % y)) := by
      simp [Atom.value,a,b,zero]
    exact ⟨by simp [Test.nonzero,Test.value,Atom.word?,Atom.value,b,IR.Cmp.eval,pos],
      (agree.put quotient q).put rem_ rem⟩

end Vive.Compiler.Correspondence.Marked

