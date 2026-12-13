-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Policy.Transport.Line
import ViveProofs.Diagnostics.Preparation

/-! Each original invocation has a selection in its own span.
    The next original instruction begins beyond this call, even
    when both carry the same location and operand list. -/
namespace ViveProofs.CoreSyntax.Policy.Transport
open Vive.Core Check Elaboration
open Diagnostics

def Span (starts : Array Nat) (size pc i : Nat) :=
  ∃ base, starts[pc]? = some base ∧ base ≤ i ∧ i < starts[pc+1]?.getD size

theorem Span.next (h : Span starts size pc i) : Span (starts.push size) more pc i := by
  obtain ⟨base,read,lo,hi⟩ := h
  obtain ⟨lt,rfl⟩ := Array.getElem?_eq_some_iff.mp read
  refine ⟨_,Array.getElem?_push_lt lt,lo,?_⟩
  by_cases eq : pc+1 = starts.size
  · simpa [eq] using hi
  have ok : pc+1 < starts.size := by omega
  simpa [ok,Array.getElem?_push_lt ok] using hi

theorem Span.last (a : Array Nat) (start : base ≤ i) (stop : i < size) : Span (a.push base) size a.size i :=
  ⟨base,by simp,start,by rw [getElem?_neg (a.push base) (a.size+1) (by simp)]; exact stop⟩

structure History (p : Program) (scope : ProcedureScope) (methods : MethodLookup) (d : Proc)
    (n : Nat) (s : Stream) (starts : Array Nat) : Prop where
  count : starts.size = n
  calls : ∀ pc, pc < n → ∀ ln, d.body[pc]? = some ln → Direct ln →
    ∃ i edge, Span starts s.1.size pc i ∧ Chosen p scope methods d ln (fun site op => Recorded s i site op edge)

private theorem prior (done : Instructions.prior (Preparation.step p scope methods d names)
    d.body (Preparation.initial d) n = .ok (last,starts)) : History p scope methods d n (stream last) starts := by
  induction n generalizing last starts with
  | zero => cases done; exact ⟨rfl,fun _ i => by omega⟩
  | succ k ih =>
    rw [Instructions.prior_next] at done
    obtain ⟨⟨b,xs⟩,step_,one⟩ := Result.bind_ok done
    have past := ih step_
    obtain ⟨next,read,result⟩ := Result.bind_ok one
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Except.ok.inj result)
    obtain ⟨extend,hits⟩ := line (Result.of_mapError read)
    refine ⟨by simp [past.count],fun j lt ln found request => ?_⟩
    by_cases same : j = k
    · subst j
      obtain ⟨fit,rfl⟩ := Array.getElem?_eq_some_iff.mp found
      change Direct d.body[k]! → _ at hits
      rw [getElem!_pos d.body k fit] at hits
      obtain ⟨inv,read_,c,_,i,e,lo,seen⟩ := hits request
      exact ⟨i,e,past.count ▸ Span.last xs lo seen.bound,inv,read_,c,seen⟩
    obtain ⟨i,e,range_,inv,read_,c,at_⟩ := past.calls j (by omega) ln found request
    exact ⟨i,e,range_.next,inv,read_,c,extend.record_ at_⟩

theorem history (ok : prepareLines p scope methods d names = .ok (b,starts)) :
    History p scope methods d d.body.size (stream b) starts := by
  rw [Preparation.read_eq, Instructions.fold_eq] at ok
  exact prior ok

end ViveProofs.CoreSyntax.Policy.Transport
