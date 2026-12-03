-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Provider.Calls.Policy
import Vive.Core.Reference.Provider.Terminal

/-! The instruction policy actually checked at a reached PC.
    Explicit faults require a separate exclusion proof. Shared
    observations are outside an isolated call. -/
namespace Vive.Core.Reference.Provider.Calls

def allowed (q : CheckedProc) (kind : CallPolicy) (ins : Instr) : Prop :=
  match ins with
  | .fault => q.excludesExplicitFault
  | .step (.call ..) .. => True
  | .step (.destination _) .. => kind == .isolated → ins.nonblockingEffect?.isNone
  | .step (.protocol _) .. | .step .choice .. => (kind == .isolated) = false
  | _ => (ins.faultArgs []).isNone

private theorem clean {q : CheckedProc} {fn : Instr → Nat → Option PolicyViolation}
    (local_ : q.LocalBody) (prior : ProcFlow.Visited q.code pc) (site : q.code[pc]? = some ins)
    (checked : q.filterMapReachable fn = .ok rows) (empty : rows.head? = none) : fn ins pc = none := by
  unfold CheckedProc.filterMapReachable at checked
  rw [CheckedProc.bodyFlow_local local_] at checked
  obtain ⟨_,flow,reply⟩ := Result.bind_ok checked
  cases r : fn ins pc with
  | none => rfl
  | some v =>
    have mem := (ProcFlow.selectLive_iff flow fn).mpr ⟨pc,ins,prior,site,r⟩
    rw [Except.ok.inj reply] at mem
    cases rows <;> contradiction

private theorem witness {q : CheckedProc} (local_ : q.LocalBody) (prior : ProcFlow.Visited q.code pc)
    (site : q.code[pc]? = some ins) (valid : q.violation? policy types = .ok none) : allowed q policy ins := by
  unfold CheckedProc.violation? at valid
  simp only [local_.1,Option.isSome_none,Bool.false_eq_true,if_false,pure_bind] at valid
  split at valid
  · cases valid
  split at valid
  · cases valid
  obtain ⟨_,checked,reply⟩ := Result.bind_ok valid
  have good := clean local_ prior site checked (Except.ok.inj reply)
  clear valid checked reply
  unfold allowed
  split at good <;> simp_all

theorem instruction {r : CallRestrictions} (code : LocalCode p)
    (checked : r.Closed kind p.procs) (source : p.findProc? root = some q) (ok : allows r root)
    (path : Prefix p policy oracle q args m h f stack mem k)
    (site : f.proc.code[f.pc]? = some ins) : allowed f.proc kind ins := by
  have here := active code (policy_closed checked) source ok path
  have cap := (Array.getElem?_eq_some_iff.mp site).1
  exact witness (code _ here.member (by omega)) here.visited site (checked _ here.member here.accepted).1

theorem excluded_fault {r : CallRestrictions} (code : LocalCode p)
    (checked : r.Closed kind p.procs) (source : p.findProc? root = some q) (ok : allows r root)
    (raised : Execution p policy oracle (Machine.frame q args) [] m h (.fault why) mem k) :
    ∃ body ∈ p.procs, allows r body.decl.name ∧ body.excludesExplicitFault ∧
      ∃ pc, ProcFlow.Visited body.code pc ∧ body.code[pc]? = some .fault := by
  obtain ⟨f,_,_,_,path,at_⟩ := raised.fault_site
  have here := active code (policy_closed checked) source ok path
  exact ⟨f.proc,here.member,here.accepted,instruction code checked source ok path at_,f.pc,here.visited,at_⟩

def Resolved (p : Checked) (r : CallRestrictions) :=
  ∀ q ∈ p.procs, allows r q.decl.name → q.excludesExplicitFault →
    ∀ pc, ProcFlow.Visited q.code pc → q.code[pc]? ≠ some .fault

theorem ordinary_exit {r : CallRestrictions} (code : LocalCode p)
    (checked : r.Closed kind p.procs) (source : p.findProc? root = some q) (ok : allows r root)
    (proof : Resolved p r)
    (run : Execution p policy oracle (Machine.frame q args) [] m h stop mem k) :
    ∃ ok out, stop = .returned ok out := by
  cases stop with
  | returned ok out => exact ⟨ok,out,rfl⟩
  | fault why =>
    obtain ⟨q,member,accepted,tag,pc,visited,site⟩ := excluded_fault code checked source ok run
    exact (proof q member accepted tag pc visited site).elim

end Vive.Core.Reference.Provider.Calls
