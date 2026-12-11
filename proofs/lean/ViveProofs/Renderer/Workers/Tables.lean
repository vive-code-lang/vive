-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.ScalarC.Tables
import ViveProofs.Renderer.Words.Algebra

/-! The index guard precedes both kinds of row read. Each returns
    the exact Core word through the same variable on success. -/

namespace ViveProofs.Renderer.Workers
open Vive.Core Native Reference Reference.Machine
open Vive.C.Scalar
open ScalarC.Workers (binding)
open ScalarC.Workers (lookup outside table entry)
variable {stored : Bool}
variable {q : CheckedProc} {w : Worker} {addr : Address} {store : Store} {slots : Slots}
variable {pc i yes no : Nat} {m : Memory} {pcs : List Nat} {v : Variable} {t : WordTable}

theorem outside_test {get : Lookup} (hx : WordVal get x k) (size : n < 2^64) :
    Test get (outside x n) (!(k.toNat < n)) := by
  have fit : CType.u64.Fits n := by
    change 0 ≤ (n : Int) ∧ (n : Int) ≤ 2^64 - 1
    omega
  have lit : Eval get (.literal .u64 n) .u64 n := eval_literal fit
  have test : Test get (.binary .lt x (.literal .u64 n)) (k.toNat < n) := by
    unfold Test
    rw [eval_binary .lt hx lit]
    change some (truth (CType.u64.convert k.toNat < CType.u64.convert n)) = _
    rw [word_cast, convert_id fit]
    simp
  unfold Test outside
  rw [eval_unary .logicalNot test]
  cases decide (k.toNat < n) <;> rfl

theorem table_value {get : Lookup} (hx : WordVal get x k) (val : t.words[k.toNat]? = some n) :
    Eval get (.index (table t) x) (table t).ty n.toNat := by
  unfold Eval
  unfold WordVal Eval at hx
  rw [Expr.eval,hx]
  simp [table,Array.getElem?_map,val]

theorem entry_value {get : Lookup} (stored : Bool) (hx : WordVal get x k) (val : t.words[k.toNat]? = some n) :
    ∃ ty, Eval get (entry t x stored) ty n.toNat := by
  unfold entry
  cases stored
  · simp only [Bool.false_eq_true,↓reduceIte]
    cases found : Progression.infer? t.words with
    | none => exact ⟨_,table_value hx val⟩
    | some p =>
      have first : WordVal get (.literal .u64 p.first.toNat) p.first := eval_literal (word_range _)
      have step : WordVal get (.literal .u64 p.step.toNat) p.step := eval_literal (word_range _)
      have scale := (eval_binary .mul step hx).trans (Words.mul p.step k)
      rw [← Progression.at_index found val]
      exact ⟨.u64,(eval_binary .add first scale).trans (Words.add _ _)⟩
  · exact ⟨_,table_value hx val⟩

private theorem lookup_exec (ready : store (addr v.place) = some ⟨v.ty,old,true⟩)
    (word : v.ty = .u64) (lit : t.words.size < 2^64)
    (read : WordVal ((State.enter [] store).lookup addr) (.load (.outer v.place)) k) :
    (lookup v t yes no stored).exec addr store =
      match t.words[k.toNat]? with
      | some u => some ⟨Vive.C.label yes,writeVar store addr v u.toNat⟩
      | none => some ⟨Vive.C.label no,store⟩ := by
  simp only [lookup,Fragment.exec_specified,execute_cons,execute_nil]
  rw [branch_exec (outside_test read lit)]
  cases h : t.words[k.toNat]? with
  | none =>
    have bad : ¬k.toNat < t.words.size := by simpa using h
    simp [bad,State.enter]
  | some n =>
    have inside := (Array.getElem?_eq_some_iff.mp h).1
    simp only [inside, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨_,value⟩ := entry_value stored read h
    exact assign_var ready value (word.symm ▸ word_range n)

theorem table_step (var : binding w i = some v) (typed : v.ty = .u64) (size : t.words.size < 2^64)
    (ok : yes ∈ pcs) (err : no ∈ pcs) (live : Aligned w addr store slots) (sep : Distinct w addr)
    (hit : q.code[pc]? = some (.step (.lookup i t) yes no))
    (ran : advance graph policy ⟨q,pc,slots⟩ [] m = .ok out) :
    ∃ s, (lookup v t yes no stored).exec addr store = some s ∧ Related q w pcs addr m out (.running s) := by
  cases src : readArg slots (.reg i) with
  | error e => simp [advance,hit,runOp,src,bind,Except.bind] at ran
  | ok k =>
    obtain ⟨_,ready⟩ := live.allocated var
    have target := lookup_exec (stored:=stored) (yes := yes) (no := no) ready typed size (live.load var typed src)
    cases val : t.words[k.toNat]? with
    | none =>
      rw [val] at target
      simp [advance,hit,runOp,src,val,bind,Except.bind,pure,Except.pure] at ran
      subst out
      exact ⟨_,target,.next err live⟩
    | some u =>
      rw [val] at target
      simp [advance,hit,runOp,src,val,bind,Except.bind,pure,Except.pure] at ran
      subst out
      exact ⟨_,target,.next ok (live.put sep var (typed.symm ▸ word_range u) (typed.symm ▸ payload_word u))⟩

end ViveProofs.Renderer.Workers
