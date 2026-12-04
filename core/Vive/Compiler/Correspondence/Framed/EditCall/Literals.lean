-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Framed.EditCall.Stable
import Vive.Compiler.Correspondence.Checkpoints

/-! A hoisted literal is available after its defining instruction
    when every path past that instruction writes it and the
    remaining instructions preserve it across calls. -/
namespace Vive.Compiler.Correspondence.Framed.EditCall.Literals
open Core Reference Frame.Order

private def writes (i : Nat) (v : UInt64) : Instr → Bool
  | .step (.set d (.lit x)) .. => d == i && x == v
  | _ => false

private def before (mark : Nat) : Instr → Bool
  | .step _ y n => decide (y ≤ mark ∧ n ≤ mark)
  | .jump j => decide (j ≤ mark)
  | _ => true

private def fits (fs : List ScalarInputs.Formal) (i : Nat) (v : UInt64) (mark : Nat) (e : Instr × Nat) :=
  writes i v e.1 || (if e.2 ≤ mark then before mark e.1 else permits fs i e.1)

def hoisted (g : Checked) (q : CheckedProc) (pc i : Nat) (v : UInt64) : Bool :=
  let key := (q.decl.name,i)
  let fs := (ScalarInputs.forwardingPlan g key).erase key
  match q.code.toList.findIdx? (writes i v) with
  | none => false
  | some mark => decide (mark < pc ∧ i < q.decl.slots.length) && Closed g fs &&
      q.code.toList.zipIdx.all (fits fs i v mark)

private theorem site {q : CheckedProc} {pc : Nat} (ok : q.code.toList.zipIdx.all pred)
    (hit : q.code[pc]? = some ins) : pred (ins,pc) := by
  apply List.all_eq_true.mp ok
  apply List.mem_zipIdx_iff_getElem?.mpr
  simpa only [Array.getElem?_toList] using hit

private theorem value (h : writes i v (.step op y n)) (bound : i < s.size) (done : Performs g d policy s op e tag t) :
    t[i]? = some (some (.word v)) := by
  unfold writes at h
  split at h <;> try contradiction
  rename_i eq
  cases eq
  obtain ⟨rfl,rfl⟩ := (by simpa using h : _ ∧ _)
  cases done with
  | primitive ran =>
    cases ran
    simp [Array.set!_eq_setIfInBounds, bound]
  | denied no => contradiction
  | scheduled no => cases no

private theorem holds (ok : q.code.toList.zipIdx.all (fits fs i v mark)) (closed : Closed g fs)
    (width : i < initial.size) (past : Actual g q policy initial pc s log) (after : mark < pc) :
    s[i]? = some (some (.word v)) := by
  induction past with
  | start => omega
  | @jump pc s log j past hit ih =>
    apply ih
    have good := site ok hit
    simp only [fits,writes,Bool.false_or,before] at good
    split at good
    · have := of_decide_eq_true good
      omega
    · omega
  | @act pc s log op y n e tag t past hit effect ih =>
    cases Bool.or_eq_true_iff.mp (site ok hit) with
    | inl fresh => exact value fresh (by rwa [past.size]) effect
    | inr keep =>
      dsimp only at keep
      split at keep
      · have h := of_decide_eq_true keep
        split at after <;> omega
      · exact (kept closed keep effect).trans (ih (by omega))
  | localTransfer _ no => contradiction

theorem hoisted_value (ok : hoisted g q pc i v) (width : initial.size = q.decl.slots.length)
    (past : Actual g q policy initial pc s log) : s[i]! = some (.word v) := by
  unfold hoisted at ok
  dsimp only at ok
  split at ok <;> try contradiction
  simp only [Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨after,bound⟩,closed⟩,all⟩ := ok
  have hit := holds all closed (width.symm ▸ bound) past after
  simp only [Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,hit,Option.getD_some]

end Vive.Compiler.Correspondence.Framed.EditCall.Literals
