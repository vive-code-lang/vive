-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.KeyLower.Workers

/-! A selected graph of reusable bodies consists of procedures from
    the original lookup, without generic parameters or key operations.
    Each retained instruction has its original lexical position. -/
namespace Vive.Core.KeyLower
open Result

def Keyless (proc : CheckedProc) := ∀ (pc : Nat) ins, proc.code[pc]? = some ins → keyOperand? ins = none

theorem reusable_parameters (h : reusableBody p q) : q.decl.params = [] := by
  simp only [reusableBody, Bool.and_eq_true, List.isEmpty_iff] at h
  exact h.1.1.1.1

theorem reusable_keys (h : reusableBody p q) : Keyless q := by
  simp only [reusableBody, Bool.and_eq_true] at h
  intro pc ins read
  obtain ⟨bound, rfl⟩ := Array.getElem?_eq_some_iff.mp read
  have none_ := h.2
  simp only [Bool.not_eq_true'] at none_
  have checked := Array.any_eq_false.mp none_ pc bound
  cases key : keyOperand? q.code[pc] <;> simp [key] at *

theorem reusable_call {pc : Nat} (ok : reusableBody p b) (site : b.code[pc]? = some (.step (.call n ts args ws) y no)) :
    p.methods.lookup n = none := by
  obtain ⟨hi,found⟩ := Array.getElem?_eq_some_iff.mp site
  simp only [reusableBody,Bool.and_eq_true,Bool.not_eq_true'] at ok
  have missing := Array.any_eq_false.mp ok.2 pc hi
  rw [found] at missing
  cases h : p.methods.lookup n <;>
    simp only [keyOperand?,h,Option.isSome_none,Option.isSome_some,Bool.false_or] at missing <;>
    first | rfl | contradiction

private theorem bodies_read (all : List ProcInstance) (rev : List CheckedProc)
    (ran : sourceBodies find reuse all rev = .ok (some procs)) :
    ∃ qs, all.mapM (find ·.name) = .ok qs ∧ (∀ i ∈ all, i.types = []) ∧
      (∀ q ∈ qs, reuse q) ∧ procs = rev.reverse ++ qs := by
  induction all generalizing rev with
  | nil => cases ran; exact ⟨[],rfl,by simp,by simp,by simp⟩
  | cons i rest ih =>
    simp only [sourceBodies] at ran
    split at ran <;> try cases ran
    rename_i plain
    obtain ⟨q,found,ran⟩ := bind_ok ran
    split at ran <;> try cases ran
    rename_i ready
    obtain ⟨ys,more,types,ok,order⟩ := ih _ ran
    refine ⟨q::ys,?_,List.forall_mem_cons.mpr ⟨by simpa using plain,types⟩,
      List.forall_mem_cons.mpr ⟨ready,ok⟩,?_⟩
    · simp only [List.mapM_cons,found,more,bind,Except.bind,pure,Except.pure]
    · simpa [List.append_assoc] using order

private theorem bodies_ready (all : List ProcInstance) (rev : List CheckedProc)
    (mapped : all.mapM (find ·.name) = .ok qs) (types : ∀ i ∈ all, i.types = [])
    (pass : ∀ q ∈ qs, reuse q = true) :
    sourceBodies find reuse all rev = .ok (some (rev.reverse ++ qs)) := by
  induction all generalizing rev qs with
  | nil => cases mapped; simp [sourceBodies,pure,Except.pure]
  | cons i rest ih =>
    rw [List.mapM_cons] at mapped
    obtain ⟨q,found,more⟩ := bind_ok mapped
    obtain ⟨ys,tail,done⟩ := bind_ok more
    cases done
    obtain ⟨empty,types⟩ := List.forall_mem_cons.mp types
    obtain ⟨ready,pass⟩ := List.forall_mem_cons.mp pass
    simp [sourceBodies,empty,found,ready,bind,Except.bind,ih (q::rev) tail types pass]

private theorem all_reachable (qs : List CheckedProc) :
    qs.allM CheckedProc.allReachable = .ok true ↔ ∀ q ∈ qs, q.allReachable = .ok true := by
  induction qs with
  | nil => simp [List.allM,pure,Except.pure]
  | cons q qs ih =>
    simp only [List.allM,List.forall_mem_cons,←ih]
    cases q.allReachable with
    | error => simp [bind,Except.bind]
    | ok b => cases b <;> simp [bind,Except.bind,pure,Except.pure]

/-- Reuse selects source bodies in instance order, all with empty
    type arguments and no unreachable instruction. -/
theorem sourceGraphWith_results (made : sourceGraphWith p find reuse all = .ok (some g)) :
    g = {p with procs := g.procs} ∧ all.mapM (find ·.name) = .ok g.procs ∧
    (∀ i ∈ all, i.types = []) ∧ ∀ q ∈ g.procs, reuse q ∧ q.allReachable = .ok true := by
  unfold sourceGraphWith at made
  obtain ⟨picked,found,made⟩ := bind_ok made
  cases picked with
  | none => cases made
  | some ps =>
    obtain ⟨qs,mapped,plain,ok,rfl⟩ := bodies_read all [] found
    obtain ⟨full,reachable,made⟩ := bind_ok made
    cases full <;> cases made
    exact ⟨rfl,mapped,plain,fun q h => ⟨ok q h,(all_reachable _).mp reachable q h⟩⟩

/-- If every lookup succeeds with a reusable body and all its instructions
    are reachable, selection returns precisely the supplied bodies. -/
theorem sourceGraphWith_of_results {all : List ProcInstance}
    (mapped : all.mapM (find ·.name) = .ok qs) (types : ∀ i ∈ all, i.types = [])
    (pass : ∀ q ∈ qs, reuse q = true ∧ q.allReachable = .ok true) :
    sourceGraphWith p find reuse all = .ok (some {p with procs := qs}) := by
  have pick := bodies_ready all [] mapped types (fun q h => (pass q h).1)
  have reach := (all_reachable qs).mpr (fun q h => (pass q h).2)
  simp [sourceGraphWith,pick,reach,bind,Except.bind,pure,Except.pure]

/-- Selection depends on the lookups of requested names and on reuse
    decisions for the bodies those lookups actually return. -/
theorem sourceBodies_congr {all : List ProcInstance} (rev : List CheckedProc)
    (lookup : ∀ i ∈ all, f i.name = g i.name)
    (agree : ∀ i ∈ all, ∀ q, f i.name = .ok q → u q = v q) :
    sourceBodies f u all rev = sourceBodies g v all rev := by
  induction all generalizing rev with
  | nil => rfl
  | cons i rest ih =>
    obtain ⟨look,lookup⟩ := List.forall_mem_cons.mp lookup
    obtain ⟨same,agree⟩ := List.forall_mem_cons.mp agree
    simp only [sourceBodies,←look]
    split
    · rfl
    cases h : f i.name with
    | error => rfl
    | ok q => simp only [bind,Except.bind,same q h,ih (q::rev) lookup agree]

theorem sourceGraphWith_workers {P : CheckedProc → Prop} (source : ∀ n q, find n = .ok q → reuse q → P q)
    (made : sourceGraphWith p find reuse all = .ok (some g)) :
    g.records = p.records ∧ g.byteData = p.byteData ∧ ∀ q ∈ g.procs, P q := by
  obtain ⟨same,mapped,_,ok⟩ := sourceGraphWith_results made
  refine ⟨by rw [same],by rw [same],fun q h => ?_⟩
  obtain ⟨_,_,ran⟩ := mapM_produced mapped h
  exact source _ _ ran (ok _ h).1

theorem sourceGraph_workers (made : sourceGraph? p all = .ok (some g)) :
    g.records = p.records ∧ g.byteData = p.byteData ∧ ∀ q ∈ g.procs, q ∈ p.procs ∧ reusableBody p q :=
  sourceGraphWith_workers (fun _ _ found ready => ⟨procedure_member found, ready⟩) made

/-- Selection either retains the discovered bodies or checks a newly
    generated program and returns a pruned subset of its workers. -/
theorem reachableNamed_origin (ok : Checked.reachableNamed p entry = .ok (graph, names)) :
    ∃ all, concreteInstances p entry = .ok all ∧
      (sourceGraph? p all = .ok (some graph) ∨
        ∃ wanted image checked, ConcreteImage.build p entry all wanted = .ok image ∧
          image.recheck = .ok checked ∧ Pruned checked graph) := by
  obtain ⟨all, found, ok⟩ := bind_ok ok
  obtain ⟨maybe, reused, done⟩ := bind_ok ok
  refine ⟨_, found, ?_⟩
  cases maybe with
  | some original => cases done; exact .inl reused
  | none =>
    rcases lowerInstances_build done with ⟨bad, _⟩ | h
    · contradiction
    · exact .inr h

end Vive.Core.KeyLower
