-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.CallFrame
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

private theorem byName_lookup (procs : List CheckedProc) (name : String) :
    (procs.foldr (fun q (m : Std.HashMap String CheckedProc) => m.insert q.decl.name q) {})[name]? =
      procs.find? (·.decl.name == name) := by
  induction procs with
  | nil => simp
  | cons q qs ih =>
    simp only [List.foldr_cons,Std.HashMap.getElem?_insert,List.find?_cons]
    cases (q.decl.name == name) <;> simp [ih]

private theorem on_exit {proc : CheckedProc} (checksKey : checks (bodies p) plan (name,i,ok) = true)
    (found : p.procs.find? (·.decl.name == name) = some proc)
    (path : Analysis.Visit (Step plan proc policy) start pc slots)
    (exits : proc.code[pc]? = some (.ret ok)) :
    slots[i]? = start[i]? := by
  have available : bodies p name = some proc.code := by
    have fetched : bodies p name = body? p.methods proc.decl proc.code := by
      simp [bodies,Thunk.get,Checked.proceduresByName,byName_lookup,found]
    rw [fetched]
    unfold body?
    split
    · rename_i blocked
      simp [checks,fetched,body?,blocked] at checksKey
    · rfl
  simp only [checks,available,Option.any_some] at checksKey
  cases got : Analysis.forward proc.code.size true Bool.and (advance proc.code plan i) with
  | none => simp [got] at checksKey
  | some states =>
    rw [got] at checksKey
    have atExit := List.all_eq_true.mp checksKey (.ret ok,pc)
      (List.mem_zipIdx_iff_getElem?.mpr (by simpa using exits))
    obtain ⟨held,seen,justified⟩ := Analysis.facts_on_visit
      (meaning := fun keep (now : Slots) => keep = true → now[i]? = start[i]?)
      got (fun _ => rfl) (fun merged valid keep => valid (by simpa [keep] using beq_iff_eq.mp merged))
      (fun valid step => by
        cases step with
        | jump atPC => exact ⟨_,by simp [advance,atPC],valid⟩
        | op atPC raw =>
          exact ⟨_,edge atPC,fun kept => (primitive_frame raw (Bool.and_eq_true_iff.mp kept).2).trans
            (valid (Bool.and_eq_true_iff.mp kept).1)⟩
        | call atPC exit same =>
          exact ⟨_,edge atPC,fun kept => (same i (Bool.and_eq_true_iff.mp kept).2).trans
            (valid (Bool.and_eq_true_iff.mp kept).1)⟩) path
    change (states[pc]?).join = some held at seen
    apply justified
    change (ok != ok || (states[pc]?).join != some false) = true at atExit
    rw [seen] at atExit
    simpa using atExit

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
