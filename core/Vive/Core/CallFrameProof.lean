-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Preservation
import Vive.Core.ScalarForwarding

namespace Vive.Core.CallFrame
open Reference

private theorem primitive (raw : runOp policy s m op = .ok out)
    (test : (match Range.writtenSlots out.ok op with
      | some changed => !changed.contains i
      | none => ScalarInputs.primitiveKeeps i op) = true) : out.slots[i]? = s[i]? := by
  cases writes : Range.writtenSlots out.ok op with
  | some changed => exact Range.reference_writes raw writes i (by simpa [writes] using test)
  | none => exact ScalarInputs.primitive_keeps raw (by simpa [writes] using test)

theorem primitive_frame (raw : runOp policy s m op = .ok out)
    (kept : keeps plan i out.ok op = true) : out.slots[i]? = s[i]? := by
  cases op <;> try exact primitive raw kept
  case call => cases raw
  case borrow dst src path =>
    obtain ⟨_,_,done⟩ := Result.bind_ok raw
    cases done
    exact Range.set_other dst _ i (by simpa [keeps] using kept)

/-- Intraprocedural call edges expose only facts justified by the plan.
    A failed window preflight also satisfies this frame condition. -/
inductive Step (plan : Plan) (proc : CheckedProc) (policy : RunPolicy) :
    Nat → Slots → Nat → Slots → Prop where
  | jump (atPC : proc.code[pc]? = some (.jump dst)) : Step plan proc policy pc s dst s
  | op (atPC : proc.code[pc]? = some (.step instr yes no))
      (raw : runOp policy s m instr = .ok out) :
      Step plan proc policy pc s (if out.ok then yes else no) out.slots
  | call (atPC : proc.code[pc]? = some (.step (.call name types args ws) yes no))
      (ok : Bool) (same : ∀ i, keeps plan i ok (.call name types args ws) = true → after[i]? = s[i]?) :
      Step plan proc policy pc s (if ok then yes else no) after

private theorem edge (atPC : code[pc]? = some (.step op yes no)) :
    ((if ok then yes else no),held && keeps plan i ok op) ∈ advance code plan i pc held := by
  cases ok <;> simp [advance,atPC]

private theorem visited (path : Analysis.Visit (Step plan proc policy) start pc slots) (i : Nat) :
    ∃ held, Path proc.code plan i (pc,held) ∧ (held = true → slots[i]? = start[i]?) := by
  induction path with
  | entry => exact ⟨true,.root List.mem_cons_self,fun _ => rfl⟩
  | next prev step ih =>
    obtain ⟨held,seen,valid⟩ := ih
    cases step with
    | jump atPC => exact ⟨held,.step seen rfl (by simp [advance,atPC]),valid⟩
    | op atPC raw =>
      exact ⟨_,.step seen rfl (edge atPC),fun kept => (primitive_frame raw (Bool.and_eq_true_iff.mp kept).2).trans
        (valid (Bool.and_eq_true_iff.mp kept).1)⟩
    | call atPC exit same =>
      exact ⟨_,.step seen rfl (edge atPC),fun kept => (same _ (Bool.and_eq_true_iff.mp kept).2).trans
        (valid (Bool.and_eq_true_iff.mp kept).1)⟩

private theorem on_exit {proc : CheckedProc} (checksKey : checks (bodies p) plan (name,i,ok) = true)
    (found : p.procs.find? (·.decl.name == name) = some proc)
    (path : Analysis.Visit (Step plan proc policy) start pc slots)
    (exits : proc.code[pc]? = some (.ret ok)) :
    slots[i]? = start[i]? := by
  obtain ⟨code,available,retains⟩ := checks_iff.mp checksKey
  obtain ⟨q,hit,rfl⟩ := body_of available
  cases Option.some.inj (hit.symm.trans found)
  obtain ⟨_,atPC,kept⟩ := visited path i
  apply kept
  simpa [intact,exits] using retains _ _ atPC

/-- Induct on both the caller prefix and the actual callee history. Recursive
    invocations need no termination assumption or trusted effect summary. -/
theorem visit (accepted : validates p plan = true) (history : History p policy proc start pc slots) :
    Analysis.Visit (Step plan proc policy) start pc slots := by
  induction history with
  | entry => exact .entry
  | jump _ atPC prior => exact .next prior (.jump atPC)
  | op _ atPC raw prior => exact .next prior (.op atPC raw)
  | windowRefused _ atPC _ prior => exact .next prior (.call atPC false (fun _ _ => rfl))
  | @call proc start pc s name types args ws yes no values parents callee ret returned ok
      _ atPC prepared found _ exits prior child =>
    apply Analysis.Visit.next prior (.call atPC ok ?_)
    intro i test
    apply ScalarInputs.restore_plain (callee := callee) prepared
    intro j pair
    have passed := List.all_eq_true.mp test (i,j) pair
    have both : (name,j,ok) ∈ plan.toList ∧ ws.any (·.position == j) = false := by simpa using passed
    have valid := List.all_eq_true.mp accepted (name,j,ok) both.1
    exact ⟨both.2,on_exit valid found child exits⟩

theorem preserved (accepted : validates p plan = true)
    (claim : (name,i,ok) ∈ plan)
    (found : p.procs.find? (·.decl.name == name) = some proc)
    (history : History p policy proc start pc slots) (exits : proc.code[pc]? = some (.ret ok)) :
    slots[i]? = start[i]? :=
  on_exit (List.all_eq_true.mp accepted _ (Std.HashSet.mem_toList.mpr claim)) found (visit accepted history) exits

end Vive.Core.CallFrame
