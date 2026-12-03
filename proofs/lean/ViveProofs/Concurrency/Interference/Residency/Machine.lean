-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Concurrency.Interference.Residency.Reads

namespace ViveProofs.Concurrency.Interference.Residency
open Vive.Core Reference

open Confluence (replace memory)
open Machine (Next)

private theorem core (direct_ : direct i) (h : Confluence.instruction i) : Confluence.basic i := by
  unfold Confluence.instruction at h
  split at h <;> first | contradiction | exact h

private theorem classify (ok : bounded ins) (plain : direct ins) :
    Confluence.basic ins ∨ ∃ op y n, ins = .step op y n ∧ readOp op := by
  rcases Bool.or_eq_true_iff.mp ok with ok | r
  · exact .inl (core plain ok)
  rcases Bool.or_eq_true_iff.mp r with ok | r
  · exact .inl (core plain (Bool.and_eq_true_iff.mp ok).1)
  cases ins <;> try contradiction
  exact .inr ⟨_,_,_,rfl,r⟩

def next (out : Next) := replace (fill (memory out)) out

private theorem write (x : Option Confluence.Field) : Confluence.apply (fill m) x = fill (Confluence.apply m x) := by
  cases x <;> rfl

private theorem from_read {f : Machine.Frame} (pc : f.proc.code[f.pc]? = some (.step op y n)) (ok : readOp op) :
    Machine.advance p policy f ks (fill m) = (Machine.advance p policy f ks m).map next := by
  have h := read (policy := policy) (s := f.slots) (m := m) ok
  cases val : runOp policy f.slots m op <;> simp only [val,Except.map] at h
  all_goals
    cases op <;> try contradiction
    all_goals simp [Machine.advance,pc,h,val,bind,Except.bind,pure,Except.pure,Except.map,next,result,replace,memory]

theorem machine {f : Machine.Frame} (pc : f.proc.code[f.pc]? = some ins) (ok : bounded ins) (plain : direct ins)
    (ran : Machine.advance p policy f ks m = .ok out) :
    Machine.advance p policy f ks (fill m) = .ok (next out) := by
  rcases classify ok plain with basic_ | ⟨op,_,_,rfl,reader⟩
  · have fit : f.proc.code[f.pc]?.any Confluence.basic := by simp [pc,basic_]
    rw [Confluence.lifted fit ran,write,←(Confluence.machine fit ran m).2]
    rfl
  · rw [from_read pc reader,ran]
    rfl

end ViveProofs.Concurrency.Interference.Residency
