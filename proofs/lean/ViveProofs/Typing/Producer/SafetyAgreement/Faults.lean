-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Typing.Producer.SafetyAgreement.Routing

/-! Each fault in the least active policy has a concrete path to a violation in the graph used for admission. Paths use only monomorphic workers from the retained selection. -/
namespace ViveProofs.Typing.Producer.SafetyAgreement

open Vive.Core Vive.Core.Typing Admission KeyLower Packages

open Instances (Denied Violation)
open ProcFlow (Visited)

theorem Frame.local_ (f : Frame a b) : a.LocalBody ↔ b.LocalBody := by rw [CheckedProc.LocalBody,CheckedProc.LocalBody,f.decl]

theorem Frame.invokes (f : Frame a b) (old : a.Invokes n ts) : b.Invokes n ts := by
  rcases old with ⟨local_,pc,_,_,_,_,seen,hit⟩ | ⟨outside,call⟩
  · obtain ⟨m,_,fetch⟩ := f.scan _ _ seen hit
    exact .inl ⟨f.local_.mp local_,pc,_,_,_,_,f.visit seen,fetch⟩
  exact .inr ⟨fun body_=>outside (f.local_.mpr body_),by rw [←f.decl];exact call⟩

/-- Restricted names have an instance path in the safety graph to
    a violating worker. The path stays inside the selected inventory. -/
def Restricted (g s : Checked) (n : String) := Denied s .noFault (workers g) (mono n)

private noncomputable def refused (g s : Checked) : Typing.Faults.Set := by
  classical
  exact .ofList ((g.procs.map fun q=>q.decl.name).filter (fun n=>decide (Restricted g s n)))

private theorem refusal : n ∈ refused g s ↔ Restricted g s n := by
  classical
  simp only [refused,Std.HashSet.mem_iff_contains,Std.HashSet.contains_ofList,List.contains_iff_mem,List.mem_filter,decide_eq_true_eq]
  constructor
  · exact And.right
  intro h
  obtain ⟨q,m,e⟩ := List.mem_map.mp (show Denied _ _ _ _ from h).member
  exact ⟨List.mem_map.mpr ⟨q,m,congrArg ProcInstance.name e⟩,h⟩

private theorem caller (match_ : Matches g s) (sel : Selects g s) (mem : q ∈ g.procs)
    (call : q.Invokes n []) (bad : Restricted g s n) : Restricted g s q.decl.name := by
  obtain ⟨b,find,align⟩ := match_ _ mem
  exact Denied.caller (worker mem) ⟨_,⟨b,find,n,[],align.invokes call,rfl⟩,sel q mem n call⟩ bad

private theorem linked (match_ : Matches g s) (mem : q ∈ g.procs)
    (target : q.decl.nativeLeaf = some (.linked w)) (cause : w.mayFault) : Restricted g s q.decl.name := by
  obtain ⟨b,find,f⟩ := match_ _ mem
  apply Denied.violation (worker mem)
  obtain ⟨seen,n⟩ := findDecl?_member find
  refine ⟨b,seen,n,fun sat=>?_⟩
  have valid := sat.1.1
  rw [←f.decl,target] at valid
  exact Bool.false_ne_true (valid.1.symm.trans cause)

private theorem explicit_ (match_ : Matches g s) (mem : q ∈ g.procs) (local_ : q.LocalBody)
    (seen : Visited q.code pc) (hit : q.code[pc]? = some .fault) (excluded : q.excludesExplicitFault = false) :
    Restricted g s q.decl.name := by
  obtain ⟨b,find,f⟩ := match_ _ mem
  obtain ⟨contains,n⟩ := findDecl?_member find
  obtain ⟨r,_,fetch⟩ := f.scan _ _ seen hit
  change b.code[pc]? = some .fault at fetch
  refine Denied.violation (worker mem) ⟨b,contains,n,fun permitted=>?_⟩
  have marked := (permitted.2 _ _ (f.local_.mp local_) (f.visit seen) fetch).1
  change b.excludesExplicitFault = true at marked
  rw [←f.explicit,excluded] at marked
  cases marked

private theorem event {set_ : Typing.Faults.Set} (none_ : keyOperand? ins = none) (caused : (ins.faultArgsWith (fun n _=>set_.contains n)).isSome)
    : ins = .fault ∨ ∃ n ts args ws y z, ins = .step (.call n ts args ws) y z ∧ n ∈ set_ := by
  unfold Instr.faultArgsWith at caused
  split at caused
  · exact .inl rfl
  · cases none_
  · cases none_
  · cases none_
  · split at caused <;> try contradiction
    exact .inr ⟨_,_,_,_,_,_,rfl,Std.HashSet.mem_iff_contains.mpr (by assumption)⟩
  cases caused

theorem restricted {unit : Admission.Prepared} (src : Vive.Core.check raw = .ok unit.checked)
    (stage : Admission.Safety unit s supplied_) (keep : sourceGraph? unit.checked all = .ok (some g))
    (targets : Preparation.Targets g) (cb : Requirements.Callbacks g)
    (vis : Requirements.Visits g n) (chosen : Typing.Faults.collect g n = .ok faults) :
    ∀ name ∈ faults, Restricted g s name := by
  have match_ := safety src stage keep targets
  have sel := (routes src stage keep).selects
  have policy : Typing.Faults.Policy g n (refused g s) := by
    constructor
    · intro q m direct
      change q.decl.nativeLeaf.any (fun leaf => match leaf with | .linked w => w.mayFault | _ => false) = true at direct
      cases leaf : q.decl.nativeLeaf <;> rw [leaf] at direct <;> try contradiction
      rename_i l
      cases l <;> try contradiction
      exact refusal.mpr (linked match_ m leaf direct)
    · rintro q m ⟨name,ts⟩ read_ reason
      have inv := Option.mem_toList.mp read_
      cases callback keep m inv
      exact refusal.mpr (caller match_ sel m (.inr ⟨cb _ m (by rw [inv];rfl),inv⟩) (refusal.mp reason))
    intro q m pc ins body_ active hit reason
    have local_ : q.LocalBody := by simpa [Typing.body,CheckedProc.LocalBody] using body_
    have live := vis _ m pc local_ active (Array.getElem?_eq_some_iff.mp hit).choose
    obtain ⟨original,keyless⟩ := (sourceGraph_workers keep).2.2 _ m
    rcases event (reusable_keys keyless pc _ hit) reason with rfl | ⟨callee,ts,args,ws,y,z,rfl,bad⟩
    · exact refusal.mpr (explicit_ match_ m local_ live hit (check_visible_faults src n q original pc active hit))
    cases (concrete_calls src keep targets m live hit).2
    exact refusal.mpr (caller match_ sel m (.inl ⟨local_,pc,args,ws,y,z,live,hit⟩) (refusal.mp bad))
  exact fun name h=>refusal.mp ((Typing.Faults.collected chosen).2 _ policy name h)

end ViveProofs.Typing.Producer.SafetyAgreement
