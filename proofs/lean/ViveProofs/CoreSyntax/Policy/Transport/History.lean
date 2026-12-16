-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Policy.Transport.Line
import Vive.Core.Check.CallTyping.Elaborated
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

private theorem keepRow {ls extra : Array Line} (at_ : ls[i]? = some x) (bound : cut ≤ ls.size) :
    (ls.extract 0 cut ++ extra ++ ls.extract cut ls.size)[if i < cut then i else i + extra.size]? = some x := by
  obtain ⟨lt,eq⟩ := Array.getElem?_eq_some_iff.mp at_
  by_cases before : i < cut
  · simp [Array.getElem?_append,Array.getElem?_extract,Nat.min_eq_left bound,before,
      show i < cut + extra.size by omega,eq,at_]
  · simp [Array.getElem?_append,Array.getElem?_extract,Nat.min_eq_left bound,before,
      show ¬ i + extra.size < cut + extra.size by omega,
      show ¬ i + extra.size < cut by omega,show ¬ i + extra.size - cut < extra.size by omega,
      show i + extra.size - cut - extra.size = i - cut by omega,
      show i - cut < ls.size - cut by omega,show cut + (i - cut) = i by omega,eq,at_]

theorem History.schedule {b : Builder} (h : History p scope methods d n (stream b) xs) :
    History p scope methods d n (stream (b.schedule d xs k).1) (b.schedule d xs k).2 := by
  apply Builder.schedule_inv (fun b xs => History p scope methods d n (stream b) xs) h
  intro b xs pc h
  simp only [Builder.reissue]
  let cut := min pc b.lines.size
  let refs := b.initializers.extract k b.initializers.size
  let addr := fun i => if i ≤ cut then i else i + refs.size
  refine ⟨by simp [h.count],fun j lt ln found request => ?_⟩
  obtain ⟨i,e,⟨base,read,lo,hi⟩,inv,read_,c,seen⟩ := h.calls j lt ln found request
  let target := if i < cut then i else i + refs.size
  have size : (b.lines.extract 0 cut ++ refs ++ b.lines.extract cut b.lines.size).size =
      b.lines.size + refs.size := by simp; unfold cut; omega
  refine ⟨target,e,?_,inv,read_,c,?_,?_⟩
  · change Span (xs.map addr) (b.lines.extract 0 cut ++ refs ++ b.lines.extract cut b.lines.size).size j target
    rw [size]
    refine ⟨addr base,by simp [read],by unfold addr target; split <;> split <;> omega,?_⟩
    simp only [Array.getElem?_map]
    change i < xs[j+1]?.getD b.lines.size at hi
    cases hnext : xs[j+1]? <;> simp only [hnext,Option.map,Option.getD] at hi ⊢
    all_goals unfold target; split <;> first | omega | (unfold addr; split <;> omega)
  · obtain ⟨row,at_,written⟩ := seen.written
    exact ⟨row,keepRow at_ (Nat.min_le_right ..),written⟩
  · exact (CallTyping.shiftCalls_lookup ..).mpr ⟨i,rfl,seen.plan⟩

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
    apply History.schedule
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
