-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.CallEffects
import Vive.Core.Instantiation.ReachProof

/-! The local facts of the call policy used by both grant
    admission and the reference execution proofs. -/
namespace Vive.Core.CallPolicy

def granted (policy : CallPolicy) (safe : Bool) : NativeLeaf → Prop
  | .linked w => w.mayFault = false ∧ (policy != .noFault → w.workerSafe) ∧ (policy == .isolated → w.isolated)
  | _ => (policy == .isolated) = false ∧ (policy == .concurrent → safe)

def Header (d : Proc) (policy : CallPolicy) (storage : Storage.Index) (external : Ty → Prop) : Prop :=
  (d.nativeFault = false ∧ d.nativeLeaf.elim True (granted policy d.threadSafeForeign)) ∧
    (policy == .isolated → d.capabilities.used = false) ∧
    (policy != .noFault → (∀ slot ∈ d.slots, ¬ external slot.ty) ∧
      ∀ cb ∈ d.callback, ∀ t ∈ storage.arguments cb.1 cb.2, ¬ external t)

variable {native : Storage.Index}

private theorem when_none (P : Prop) [Decidable P] (a : α) (rest : Option α) :
    (if P then some a else rest) = none ↔ ¬P ∧ rest = none := by
  split <;> simp_all

theorem declarationIssue_none (policy : CallPolicy) (d : Proc) :
    policy.declarationIssue? native d = none ↔ Header d policy native (fun t => nativeInput native t) := by
  unfold declarationIssue? Header Proc.nativeFault Proc.lendsStore
  simp only [Proc.slots,List.forall_mem_append,nativeInput]
  cases cb : d.callback <;> simp only [Option.any,Option.mem_def,Storage.Index.external]
  all_goals
    cases h : d.nativeLeaf with
    | none => simp [Id.run,Id,pure,bind,when_none,not_and,not_exists,and_assoc,Storage.Index.external]
    | some leaf =>
      cases leaf <;> simp [Id.run,Id,pure,bind,granted,when_none,not_and,not_exists,and_assoc,Storage.Index.external]

def allowed (kind : CallPolicy) (ins : Instr) : Prop :=
  match ins with
  | .fault => False
  | .step (.call ..) .. => True
  | .step (.destination _) .. => kind == .isolated → ins.nonblockingEffect?.isNone
  | .step (.protocol _) .. | .step .choice .. => (kind == .isolated) = false
  | _ => (ins.faultArgs {}).isNone

def arguments (kind : CallPolicy) (storage : Storage.Index) (external : Ty → Prop) : Instr → Prop
  | .step (.call name types ..) .. => kind != .noFault → ∀ t ∈ storage.arguments name types, ¬ external t
  | _ => True

theorem instructionIssue_none (policy : CallPolicy) :
    policy.instructionIssue? native ins pc = none ↔
      allowed policy ins ∧ arguments policy native (fun t => nativeInput native t) ins := by
  cases ins
  case' step op _ _ => cases op
  all_goals dsimp only [instructionIssue?,allowed,arguments]
  all_goals simp [when_none,not_and,not_exists,nativeInput,Storage.Index.external]

private theorem members (q : CheckedProc) (read : q.filterMapReachable f = .ok rows) :
    x ∈ rows ↔ ∃ pc ins, q.LocalBody ∧ ProcFlow.Visited q.code pc ∧ q.code[pc]? = some ins ∧ f ins pc = some x := by
  unfold CheckedProc.filterMapReachable at read
  by_cases h : q.LocalBody
  · rw [CheckedProc.bodyFlow_local h] at read
    obtain ⟨_,flow,done⟩ := Result.bind_ok read
    cases done
    simp only [h,true_and]
    exact ProcFlow.selectLive_iff flow f
  · rw [CheckedProc.bodyFlow_callback h] at read
    cases read
    simp [ProcFlow.selectLive_eq,h]

def Satisfies (q : CheckedProc) (policy : CallPolicy) (storage : Storage.Index) (external : Ty → Prop) : Prop :=
  Header q.decl policy storage external ∧
    ∀ pc ins, q.LocalBody → ProcFlow.Visited q.code pc → q.code[pc]? = some ins →
      allowed policy ins ∧ arguments policy storage external ins

theorem satisfies_iff {q : CheckedProc} (read : q.violation? policy native = .ok issue) :
    Satisfies q policy native (fun t => nativeInput native t) ↔ issue = none := by
  unfold CheckedProc.violation? at read
  unfold Satisfies
  rw [← declarationIssue_none]
  cases sig : declarationIssue? policy native q.decl with
  | some reason =>
    rw [sig] at read
    cases read
    simp
  | none =>
    simp only [sig,pure_bind,CheckedProc.firstReachable?_eq] at read
    simp only [true_and]
    obtain ⟨rows,sites,done⟩ := Result.bind_ok read
    cases done
    constructor
    · intro all
      cases rows with
      | nil => rfl
      | cons x xs =>
        obtain ⟨pc,ins,local_,prior,found,bad⟩ := (members q sites).mp (List.mem_cons_self (a := x))
        rw [(instructionIssue_none (pc := pc) policy).mpr (all pc ins local_ prior found)] at bad
        cases bad
    · intro empty pc ins local_ prior found
      apply (instructionIssue_none (pc := pc) policy).mp
      cases fn : policy.instructionIssue? native ins pc with
      | none => rfl
      | some why =>
        have m := (members q sites).mpr ⟨pc,ins,local_,prior,found,fn⟩
        cases rows <;> contradiction

theorem native_fault_excluded (valid : CheckedProc.violation? q policy types = .ok none) :
    q.decl.nativeFault = false := ((satisfies_iff valid).mpr rfl).1.1.1

theorem allows_provider (valid : CheckedProc.violation? q policy types = .ok none)
    (decl : q.decl.nativeLeaf = some leaf) : granted policy q.decl.threadSafeForeign leaf := by
  have h := ((satisfies_iff valid).mpr rfl).1.1.2
  rw [decl] at h
  exact h

theorem allows_site {q : CheckedProc} (local_ : q.LocalBody) (prior : ProcFlow.Visited q.code pc)
    (site : q.code[pc]? = some ins) (valid : q.violation? policy types = .ok none) : allowed policy ins :=
  (((satisfies_iff valid).mpr rfl).2 pc ins local_ prior site).1

/-- A feasible fault in an admitted body must come from an excluded
    callee. -/
theorem faulting_callee {q : CheckedProc} {blocked : String → List Ty → Bool}
    (valid : q.violation? policy native = .ok none) (local_ : q.LocalBody)
    (seen : ProcFlow.Visited q.code pc) (read : q.code[pc]? = some ins)
    (fault : (ins.faultArgsWith blocked).isSome) :
    ∃ n ts, q.Invokes n ts ∧ blocked n ts := by
  have law := allows_site local_ seen read valid
  cases ins <;> try contradiction
  case step op _ _ =>
    cases op <;> try contradiction
    case equal | compareKeys =>
      dsimp only [allowed,Instr.faultArgs,Instr.faultArgsWith] at law fault
      simp at law fault
      contradiction
    case call =>
      dsimp only [Instr.faultArgsWith] at fault
      split at fault <;> try contradiction
      exact ⟨_,_,.inl ⟨local_,pc,_,_,_,_,seen,read⟩,by assumption⟩

private theorem declaration_pc (hit : declarationIssue? policy native d = some issue) : issue.pc = none := by
  simp only [declarationIssue?,Id.run,Id,pure,bind] at hit
  repeat' first | (cases Option.some.inj hit; rfl) | contradiction | split at hit

private theorem instruction_pc (hit : instructionIssue? policy native ins pc = some issue) : issue.pc = some pc := by
  cases ins <;> try contradiction
  case' step op _ _ => cases op <;> try contradiction
  all_goals dsimp only [instructionIssue?] at hit
  all_goals (try split at hit) <;> first | contradiction | (cases Option.some.inj hit; rfl)

/-- A local refusal identifies a declaration issue or a feasible
    instruction of the body, including the original policy reason. -/
inductive Issue (policy : CallPolicy) (native : Storage.Index) (q : CheckedProc) (issue : PolicyViolation) : Prop where
  | header (decl : policy.declarationIssue? native q.decl = some issue) (position : issue.pc = none)
  | instruction (decl : policy.declarationIssue? native q.decl = none) (local_ : q.LocalBody)
      (seen : ProcFlow.Visited q.code pc) (lookup : q.code[pc]? = some ins)
      (cause : policy.instructionIssue? native ins pc = some issue) (position : issue.pc = some pc)

theorem issue_at {q : CheckedProc} (read : q.violation? policy native = .ok (some issue)) :
    Issue policy native q issue := by
  unfold CheckedProc.violation? at read
  cases sig : declarationIssue? policy native q.decl with
  | some v =>
    rw [sig] at read
    cases read
    exact .header sig (declaration_pc sig)
  | none =>
    simp only [sig,pure_bind,CheckedProc.firstReachable?_eq] at read
    obtain ⟨rows,sites,done⟩ := Result.bind_ok read
    cases rows with
    | nil => cases done
    | cons first rest =>
      cases done
      obtain ⟨pc,ins,local_,prior,found,bad⟩ := (members q sites).mp List.mem_cons_self
      exact .instruction sig local_ prior found bad (instruction_pc bad)

end Vive.Core.CallPolicy
