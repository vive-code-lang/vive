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

private abbrev Buffer := MProd (Option (Option Checked)) (List CheckedProc)

private def read (find : String → Result CheckedProc) (reuse : CheckedProc → Bool)
    (i : ProcInstance) (s : Buffer) : Result (ForInStep Buffer) := do
  if !i.types.isEmpty then return .done ⟨some none,s.snd⟩
  let q ← find i.name
  if reuse q then return .yield ⟨none,q::s.snd⟩
  else return .done ⟨some none,s.snd⟩

private theorem collected (all : List ProcInstance)
    (h : forIn all ⟨none,rev⟩ (read find reuse) = .ok s) :
    s.fst = some none ∨ s.fst = none ∧ (∀ i ∈ all, i.types = []) ∧ ∃ procs,
      all.mapM (find ·.name) = .ok procs ∧ (∀ q ∈ procs, reuse q) ∧ s.snd.reverse = rev.reverse ++ procs := by
  induction all generalizing rev with
  | nil => cases h; exact .inr ⟨rfl,by simp,[],rfl,by simp,by simp⟩
  | cons i is ih =>
    rw [List.forIn_cons] at h
    obtain ⟨_,action,done⟩ := bind_ok h
    unfold read at action
    split at action
    · cases action; cases done; exact .inl rfl
    rename_i concrete_
    simp only [pure_bind] at action
    obtain ⟨q,found,use_⟩ := bind_ok action
    split at use_
    · rename_i allowed
      cases use_
      rcases ih done with stop | ⟨go,types,qs,each,pass,order⟩
      · exact .inl stop
      refine .inr ⟨go,List.forall_mem_cons.mpr ⟨by simpa using concrete_,types⟩,
        q::qs,?_,List.forall_mem_cons.mpr ⟨allowed,pass⟩,?_⟩
      · simp only [List.mapM_cons,found,each,bind,Except.bind,pure,Except.pure]
      simpa [List.append_assoc] using order
    · cases use_; cases done; exact .inl rfl

private abbrev Status := MProd (Option (Option Checked)) PUnit

private def inspectReuse (q : CheckedProc) (_ : Status) : Result (ForInStep Status) := do
  if ← q.allReachable then return .yield ⟨none,()⟩
  else return .done ⟨some none,()⟩

private theorem inspected (qs : List CheckedProc) (ran : forIn qs ⟨none,()⟩ inspectReuse = .ok s) :
    s.fst = some none ∨ s.fst = none ∧ ∀ q ∈ qs, q.allReachable = .ok true := by
  induction qs with
  | nil => cases ran; simp
  | cons q qs ih =>
    rw [List.forIn_cons] at ran
    obtain ⟨_,test,done⟩ := bind_ok ran
    obtain ⟨b,found,step⟩ := bind_ok test
    cases b <;> cases step
    · cases done; exact .inl rfl
    rcases ih done with stop | ⟨pass,others⟩
    · exact .inl stop
    exact .inr ⟨pass,List.forall_mem_cons.mpr ⟨found,others⟩⟩

/-- Reuse selects source bodies in instance order, all with empty
    type arguments and no unreachable instruction. -/
theorem sourceGraphWith_results (made : sourceGraphWith p find reuse all = .ok (some g)) :
    g = {p with procs := g.procs} ∧ all.mapM (find ·.name) = .ok g.procs ∧
    (∀ i ∈ all, i.types = []) ∧ ∀ q ∈ g.procs, reuse q ∧ q.allReachable = .ok true := by
  unfold sourceGraphWith at made
  obtain ⟨a,selected,made⟩ := bind_ok made
  rcases collected all selected with stop | ⟨go,types,qs,mapped,reuse_,order⟩
  · simp only [stop] at made
    cases made
  change a.snd.reverse = qs at order
  subst qs
  simp only [go,pure_bind] at made
  obtain ⟨b,scanned,made⟩ := bind_ok made
  rcases inspected _ scanned with stop | ⟨pass,full⟩
  · simp only [stop] at made
    cases made
  simp only [pass,pure_bind] at made
  cases made
  exact ⟨rfl,mapped,types,fun q hit => ⟨reuse_ _ hit,full _ hit⟩⟩

private theorem collect_ready (all : List ProcInstance) (rev : List CheckedProc)
    (mapped : all.mapM (find ·.name) = .ok qs) (types : ∀ i ∈ all, i.types = [])
    (pass : ∀ q ∈ qs, reuse q = true) :
    forIn all ⟨none,rev⟩ (read find reuse) = .ok ⟨none,qs.reverse ++ rev⟩ := by
  induction all generalizing rev qs with
  | nil => cases mapped; rfl
  | cons i is ih =>
    rw [List.mapM_cons] at mapped
    obtain ⟨q,found,more⟩ := bind_ok mapped
    obtain ⟨next,rest,done⟩ := bind_ok more
    cases done
    obtain ⟨empty,types⟩ := List.forall_mem_cons.mp types
    obtain ⟨ready,pass⟩ := List.forall_mem_cons.mp pass
    have first : read find reuse i ⟨none,rev⟩ = .ok (.yield ⟨none,q::rev⟩) := by
      simp [read,empty,found,ready,bind,Except.bind,pure,Except.pure]
    rw [List.forIn_cons,first]
    simpa [bind,Except.bind,List.append_assoc] using ih (q::rev) rest types pass

private theorem inspect_ready (qs : List CheckedProc) (pass : ∀ q ∈ qs, q.allReachable = .ok true) :
    forIn qs ⟨none,()⟩ inspectReuse = .ok ⟨none,()⟩ := by
  induction qs with
  | nil => rfl
  | cons q qs ih =>
    obtain ⟨ready,pass⟩ := List.forall_mem_cons.mp pass
    rw [List.forIn_cons]
    simp [inspectReuse,ready,bind,Except.bind,pure,Except.pure,ih pass]

/-- If every lookup succeeds with a reusable body and all its instructions
    are reachable, selection returns precisely the supplied bodies. -/
theorem sourceGraphWith_of_results {all : List ProcInstance}
    (mapped : all.mapM (find ·.name) = .ok qs) (types : ∀ i ∈ all, i.types = [])
    (pass : ∀ q ∈ qs, reuse q = true ∧ q.allReachable = .ok true) :
    sourceGraphWith p find reuse all = .ok (some {p with procs := qs}) := by
  have first := collect_ready all [] mapped types (fun x h => (pass x h).1)
  have last := inspect_ready qs (fun x h => (pass x h).2)
  unfold sourceGraphWith
  change (forIn all ⟨none,[]⟩ (read find reuse) >>= _) = _
  rw [first]
  simp only [bind,Except.bind,List.append_nil,List.reverse_reverse,pure,Except.pure]
  change (forIn qs ⟨none,()⟩ inspectReuse >>= _) = _
  rw [last]
  rfl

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
