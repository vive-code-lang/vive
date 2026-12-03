-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.CallEffects.Policy
import Vive.Core.Typing.Faults

/-! Compare the production compiler's reachable fault restrictions
    with the closure of syntactic causes. Whenever its walk sees
    every cause, that closure is included in the production bound. -/
namespace Vive.Core.Capabilities
open Typing (body)
open Typing.Faults (Covers potential)

def relevant (ins : Instr) := (ins.faultArgsWith fun _ _ => true).isSome

private theorem needs_visit {ins : Instr} (h : (ins.faultArgsWith policy).isSome) : relevant ins := by
  cases ins <;> try exact h
  rename_i op y n
  cases op <;> first | exact h | rfl

def visible (q : CheckedProc) :=
  let flow := (ProcFlow.ofCode q.code).toOption
  (!q.decl.callback.isSome || !body q) && q.code.toList.zipIdx.all fun (ins,pc) =>
    !relevant ins || (body q && flow.any (fun f => f.live[pc]?.getD false) &&
      (!q.excludesExplicitFault || !(ins matches .fault)))

private theorem local_iff : body q ↔ q.LocalBody := by
  simp [body,CheckedProc.LocalBody]

private theorem observes (ok : visible q) (site : (ins,pc) ∈ q.code.toList.zipIdx) (need : relevant ins) :
    q.LocalBody ∧ ProcFlow.Visited q.code pc ∧ (ins = .fault → q.excludesExplicitFault = false) := by
  have all := List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).2 _ site
  simp only [need,Bool.not_true,Bool.false_or,Bool.and_eq_true] at all
  obtain ⟨⟨local_,reached⟩,safe⟩ := all
  refine ⟨local_iff.mp local_,?_,?_⟩
  · cases run : ProcFlow.ofCode q.code
    · rw [run] at reached
      contradiction
    rename_i flow
    apply ((ProcFlow.mask_exact run).2 pc).mp
    simp only [run,Except.toOption,Option.any_some] at reached
    cases h : flow.live[pc]? <;> simp [h] at reached ⊢; assumption
  intro eq
  simpa [eq] using safe

private theorem follows {q : CheckedProc} (ok : visible q) (hit : q.decl.callback = some (n,ts)) : q.Invokes n ts := by
  right
  refine ⟨?_,hit⟩
  have disj := (Bool.and_eq_true_iff.mp ok).1
  intro local_
  simp [hit,local_iff.mpr local_] at disj

private theorem covers {p : Checked} {c : CallRestrictions} (h : c.Closed .noFault p.procs) (mem : q ∈ p.procs) (vis : visible q) : Covers c.blocked q := by
  by_cases here : q.decl.name ∈ c.blocked
  · exact ⟨fun _ => here,fun _ _ _ => here,fun _ _ _ => here⟩
  obtain ⟨ok,sites,ran,edges⟩ := h q mem here
  have allowed {name ts} (used : q.Invokes name ts) := edges _ ((CheckedProc.callSites_iff ran).mpr used)
  constructor
  · intro leaf
    change q.decl.nativeLeaf.any (fun leaf => match leaf with | .linked w => w.mayFault | _ => false) = true at leaf
    cases decl : q.decl.nativeLeaf <;> rw [decl] at leaf <;> try contradiction
    rename_i worker
    cases worker <;> try contradiction
    have no := (CallPolicy.allows_provider ok decl).1
    simp [no] at leaf
  · rintro ⟨n,ts⟩ cb has
    exact (allowed (follows vis (Option.mem_toList.mp cb)) has).elim
  intro ins inside fault
  obtain ⟨pc,hi,fetch⟩ := Array.mem_iff_getElem.mp (Array.mem_toList_iff.mp inside)
  have read : q.code[pc]? = some ins := by simp [hi,fetch]
  have site : (ins,pc) ∈ q.code.toList.zipIdx := List.mem_zipIdx_iff_getElem?.mpr (by simpa using read)
  obtain ⟨local_,seen,actual⟩ := observes vis site (needs_visit fault)
  have law := CallPolicy.allows_site local_ seen read ok
  cases ins with
  | fault =>
    have no := actual rfl
    change q.excludesExplicitFault = true at law
    rw [no] at law
    contradiction
  | ret _ | jump _ => contradiction
  | step op y n =>
    cases op with
    | call name ts args ws =>
      have used : q.Invokes name ts := .inl ⟨local_,pc,args,ws,y,n,seen,read⟩
      have no := allowed used
      simp [Instr.faultArgsWith,←Std.HashSet.mem_iff_contains,no] at fault
    | _ =>
      try contradiction
      all_goals simp [CallPolicy.allowed,Instr.faultArgs,Instr.faultArgsWith] at law fault
      all_goals contradiction

theorem covers_visible {p : Checked} (ran : p.faultingProcs = .ok names) (mem : q ∈ p.procs) (vis : visible q) :
    Covers (.ofList names) q := by
  obtain ⟨r,issued,reported⟩ := Result.bind_ok ran
  cases Except.ok.inj reported
  obtain ⟨set,all⟩ := Checked.restrictions_closed issued
  rw [←set]
  exact covers all mem vis

theorem covers_faults {p : Checked} (ran : p.faultingProcs = .ok names) (vis : ∀ q ∈ p.procs, visible q) :
    ∀ n ∈ potential p, n ∈ Std.HashSet.ofList names :=
  Typing.Faults.potential_least (fun _ m => covers_visible ran m (vis _ m))

end Vive.Core.Capabilities
