-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.CallEffects
import Vive.Core.Instantiation.ReachProof

/-! The local facts of the call policy used by both grant
    admission and the reference execution proofs. -/
namespace Vive.Core.CallPolicy

def granted (policy : CallPolicy) (safe : Bool) : NativeLeaf → Prop
  | .linked w => w.mayFault = false ∧ (policy != .noFault → w.workerSafe) ∧ (policy == .isolated → w.isolated)
  | _ => (policy == .isolated) = false ∧ (policy == .concurrent → safe)

theorem allows_provider (valid : CheckedProc.violation? q policy types = .ok none)
    (decl : q.decl.nativeLeaf = some leaf) : granted policy q.decl.threadSafeForeign leaf := by
  cases leaf with
  | linked w =>
    refine ⟨?_,?_,?_⟩
    · cases fault : w.mayFault
      · rfl
      · simp [CheckedProc.violation?,decl,fault,bind,Except.bind,pure,Except.pure] at valid
    · intro asked
      apply Decidable.byContradiction
      intro x
      have blocked : w.workerSafe = false := Bool.eq_false_iff.mpr x
      cases fault : w.mayFault <;> simp [CheckedProc.violation?,decl,asked,blocked,fault,bind,Except.bind,pure,Except.pure] at valid
    · intro asked
      apply Decidable.byContradiction
      intro x
      have blocked : w.isolated = false := Bool.eq_false_iff.mpr x
      cases fault : w.mayFault <;> cases unsafe_ : (policy != .noFault && !w.workerSafe) <;>
        simp [CheckedProc.violation?,decl,asked,blocked,fault,unsafe_,bind,Except.bind,pure,Except.pure] at valid
  | _ =>
    unfold granted
    cases isolated : (policy == .isolated)
    · refine ⟨rfl,fun concur => ?_⟩
      cases safe : q.decl.threadSafeForeign
      · simp [CheckedProc.violation?,decl,isolated,concur,safe,bind,Except.bind,pure,Except.pure] at valid
      · rfl
    · simp [CheckedProc.violation?,decl,isolated,bind,Except.bind,pure,Except.pure] at valid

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

theorem allows_site {q : CheckedProc} (local_ : q.LocalBody) (prior : ProcFlow.Visited q.code pc)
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

end Vive.Core.CallPolicy
