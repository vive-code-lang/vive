-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Analysis.Reachable
import Vive.Core.ScalarForwarding
import Vive.Compiler.Correspondence.Checkpoints
import Vive.Compiler.Correspondence.Iteration.Effects
import Vive.Compiler.Correspondence.WindowCalls

/-! Preserve a parent slot through ordinary commands and calls. A
    window restores its saved parent. A whole-view call can also keep
    the slot if the worker preserves its corresponding formal. -/

namespace Vive.Compiler.Correspondence.Iteration.Cells
open Core Reference Frame Frame.Order

/-- The operand in a local worker may itself travel through read-only
    calls. Follow its physical argument positions, including recursive calls. -/
private abbrev inputs (i : Nat) := CallFrame.targets (fun _ => []) i

private def clear (i : Nat) : Op → Bool
  | .call .. => true
  | op => Homes.stable op i || ScalarInputs.primitiveKeeps i op

private def dependencies (g : Checked) (key : String × Nat) : Result (List (String × Nat)) :=
  match g.findProc? key.1 with
  | none => .error "unknown worker"
  | some q =>
    if q.decl.nativeLeaf.isNone && q.code.all (fun ins => (instructionOp ins).all (clear key.2)) then
      .ok (q.code.toList.flatMap (inputs key.2))
    else .error "operand may change"

def keepsInput (g : Checked) (name : String) (slot : Nat) :=
  (Analysis.Reachable.reachableFromRoots [(name,slot)] (dependencies g)).isOk

private abbrev Closed (g : Checked) (keys : List (String × Nat)) :=
  ∀ key ∈ keys, ∃ needed, dependencies g key = .ok needed ∧ needed ⊆ keys

private theorem localStep (closed : Closed g keys) (member : (name,i) ∈ keys)
    (found : g.findProc? name = some q) :
    q.decl.nativeLeaf = none ∧
      ∀ {pc : Nat} {op : Op} {y n : Nat}, q.code[pc]? = some (.step op y n) →
        clear i op ∧ inputs i (.step op y n) ⊆ keys := by
  obtain ⟨deps,ok,subset⟩ := closed _ member
  simp only [dependencies,found] at ok
  split at ok <;> try contradiction
  rename_i ready
  cases ok
  obtain ⟨ordinary,all⟩ := Bool.and_eq_true_iff.mp ready
  refine ⟨Option.isNone_iff_eq_none.mp ordinary,?_⟩
  intro pc op y n site
  have at_ := Array.mem_of_getElem? site
  exact ⟨Array.all_eq_true'.mp all _ at_, fun _ arg =>
    subset (List.mem_flatMap.mpr ⟨_,Array.mem_toList_iff.mpr at_,arg⟩)⟩

private theorem called (entry : (i,j) ∈ args.zipIdx) :
    (name,j) ∈ inputs i (.step (.call name ts args ws) y n) := by
  apply List.mem_filterMap.mpr
  exact ⟨_,entry,by simp⟩

private theorem scheduled (ok : ScalarInputs.primitiveKeeps i op)
    (ran : Provider.Observed d op s tag out) : out[i]? = s[i]? :=
  ScalarInputs.scheduled_keeps ran (by cases ran <;> first | exact ok | contradiction)

private theorem fixed (closed : Closed g keys) (ran : Provider.History g policy supply q start pc out) :
    ∀ name i, (name,i) ∈ keys → g.findProc? name = some q → out[i]? = start[i]? := by
  induction ran with
  | entry => intros; rfl
  | jump _ _ prior | denied _ _ _ prior | windowRefused _ _ _ prior => exact prior
  | op _ site raw prior =>
    intro name i member found
    have keep := ((localStep closed member found).2 site).1
    unfold clear at keep
    split at keep
    · contradiction
    · apply Eq.trans _ (prior name i member found)
      exact (Bool.or_eq_true_iff.mp keep).elim (Homes.sameSlot raw) (ScalarInputs.primitive_keeps raw)
  | scheduled _ site raw prior =>
    intro name i member found
    have keep := ((localStep closed member found).2 site).1
    unfold clear at keep
    split at keep
    · cases raw
    · apply Eq.trans _ (prior name i member found)
      exact (Bool.or_eq_true_iff.mp keep).elim (Homes.sameScheduled raw) (scheduled · raw)
  | call _ site prep target _ _ prior child =>
    intro name i member found
    apply Eq.trans _ (prior name i member found)
    apply Core.Range.restore_preserves_slot
    intro j pair
    have forwarded := ((localStep closed member found).2 site).2 (called pair)
    exact restore_formal prep (List.mem_zipIdx_iff_getElem?.mp pair)
      (child _ _ forwarded (by simpa using target))
  | native _ site prep target leaf _ prior =>
    intro name i member found
    apply Eq.trans _ (prior name i member found)
    apply Core.Range.restore_preserves_slot
    intro j pair
    have forwarded := ((localStep closed member found).2 site).2 (called pair)
    have local_ := (localStep closed forwarded (by simpa using target)).1
    rw [leaf] at local_
    contradiction

theorem keptInput (found : g.findProc? name = some q) (kept : keepsInput g name i)
    (hist : Provider.History g policy supply q initial pc returned) : returned[i]? = initial[i]? := by
  unfold keepsInput at kept
  cases done : Analysis.Reachable.reachableFromRoots [(name,i)] (dependencies g) with
  | error => rw [done] at kept; contradiction
  | ok keys =>
    obtain ⟨_,reach,closed⟩ := Analysis.Reachable.reachableFromRoots_exact done
    exact fixed closed hist _ _ ((reach _).2 (.root (by simp))) found

def retains (graph : Checked) (root : Nat) (op : Op) : Bool :=
  Homes.stable op root || match op with
  | .call name _ args ws => (graph.findProc? name).any fun proc =>
    proc.decl.nativeLeaf.isNone && args.zipIdx.any fun (slot,pos) =>
      slot == root && !(args.drop (pos+1)).contains root &&
        (ws.any (·.position == pos) || keepsInput graph name pos)
  | _ => ScalarInputs.primitiveKeeps root op

theorem retained (rule : retains graph root op) (step : Performs graph d policy s op sample ok t)
    (fit : root < s.size) : t[root]? = s[root]? := by
  obtain plain|special := Bool.or_eq_true_iff.mp rule
  · exact stable step plain
  split at special
  case h_1 name types args ws =>
    cases found : graph.findProc? name with
    | none => rw [found] at special; contradiction
    | some q =>
      simp only [found,Option.any_some,Bool.and_eq_true,Option.isNone_iff_eq_none,List.any_eq_true] at special
      obtain ⟨local_,⟨slot,j⟩,at_,receiver⟩ := special
      simp only [Bool.and_eq_true,beq_iff_eq,Bool.not_eq_true',
        Bool.or_eq_true,List.any_eq_true] at receiver
      obtain ⟨⟨rfl,last⟩,where_⟩ := receiver
      simp at last
      have arg := List.mem_zipIdx_iff_getElem?.mp at_
      rcases where_ with ⟨w,inside,rfl⟩ | kept
      · exact step.parent found local_ inside arg last fit
      cases step with
      | primitive raw | denied raw => contradiction
      | scheduled event => cases event
      | declined _ => rfl
      | returned reply =>
        obtain ⟨_,_,_,_,_,prep,hist,_,rfl⟩ := reply.worker found local_
        exact restored_slot arg last fit (restore_formal prep arg (keptInput found kept hist))
  case h_2 notCall =>
    cases step with
    | primitive raw => exact ScalarInputs.primitive_keeps raw special
    | scheduled raw => exact scheduled special raw
    | denied _ | declined _ => rfl
    | returned _ => exact (notCall _ _ _ _ rfl).elim

theorem retained_value (rule : retains graph root op) (step : Performs graph d policy s op sample ok t) :
    liveAt t root = liveAt s root := by
  by_cases fit : root < s.size
  · simp only [liveAt,retained rule step fit]
  · have outside := Nat.le_of_not_gt fit
    simp only [liveAt,Array.getElem?_eq_none outside,Array.getElem?_eq_none (step.size.symm ▸ outside)]

end Vive.Compiler.Correspondence.Iteration.Cells
