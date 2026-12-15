-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Optimize.Elision.Flow
import Vive.Core.Optimize.Elision.Walk

/-! Recheck a removed word refusal in the worker whose history the
    comparison follows. Caller and callee frames are opaque. -/
namespace Vive.Compiler.Optimization.WordGuards
open Core Reference Optimizer

private theorem width (view : readWords s i = .ok cells) : Elision.extent s i = cells.size := by
  have count : Loops.Incoming.length s i = cells.size := by
    simp [Loops.Incoming.length,readLength_of_readWords view,Except.toOption]
  unfold Elision.extent
  rw [count]
  cases h : s[i]?.join with
  | none => rfl
  | some v =>
    cases v <;> first | rfl | simp only [readWords,liveAt,h,bind,Except.bind] at view; cases view

private def wordAccess (op : Op) := op matches .load .. | .store ..

private theorem passed (kind : wordAccess op)
    (fits : ∀ a : Access, Access.ofOp op = some a → ∀ v, readArg s a.index = .ok v →
      v.toNat + a.width ≤ Elision.extent s a.owner) (ran : runOp policy s m op = .ok out) : out.ok := by
  cases op <;> try contradiction
  case load dst owner idx =>
    obtain ⟨cells,view,rest⟩ := Result.bind_ok ran
    obtain ⟨i,read,done⟩ := Result.bind_ok rest
    have inside : i.toNat < cells.size := by
      simpa [width view] using fits ⟨.words,owner,idx,1⟩ rfl i read
    dsimp only at done
    rw [getElem?_pos cells i.toNat inside] at done
    cases done
    rfl
  case store owner idx val =>
    obtain ⟨v,live,rest⟩ := Result.bind_ok ran
    cases v <;> try cases rest
    case owner epoch cells =>
      obtain ⟨i,read,rest⟩ := Result.bind_ok rest
      obtain ⟨_,_,done⟩ := Result.bind_ok rest
      have view : readWords s owner = .ok cells.toSubarray := by simp [readWords,live,bind,Except.bind,pure,Except.pure]
      have inside : i.toNat < cells.size := by
        simpa [width view,Array.toSubarray,Subarray.size] using fits ⟨.words,owner,idx,1⟩ rfl i read
      dsimp only at done
      split at done
      · omega
      · cases done; rfl

def selected (q : CheckedProc) (pc : Nat) (op : Op) :=
  wordAccess op && decide (q.code[pc]?.bind Access.atInstr = Access.ofOp op) &&
    (Elision.selectSites q .opaque {} {} #[pc]).pcs.contains pc

def Holds (q : CheckedProc) (pc : Nat) (s : Slots) :=
  ∀ {op policy m out}, selected q pc op → runOp policy s m op = .ok out → out.ok = true

theorem valid (path : Analysis.Visit (RawStep q policy) start pc s) (arity : start.size = q.decl.slots.length) :
    Holds q pc s := by
  have walk : Elision.Scope.Path {} q policy start pc s := by
    induction path with
    | entry => exact .enter
    | next _ edge ih => exact .edge ih rfl rfl edge
  intro op pol m out hit run
  simp only [selected,Bool.and_eq_true,decide_eq_true_eq] at hit
  obtain ⟨⟨kind,site⟩,admitted⟩ := hit
  apply passed kind _ run
  intro a at_ v read
  exact (Elision.selectSites q .opaque {} {} #[pc]).guarded (by simp [Elision.Row.Holds]) (Nat.le_of_eq arity.symm)
    walk admitted (site.trans at_) read rfl

end Vive.Compiler.Optimization.WordGuards
