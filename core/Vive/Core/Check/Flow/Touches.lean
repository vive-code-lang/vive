-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.Flow.Operands
import Vive.Core.Check.Live
import Vive.Core.IR.Traversal

/-! Variable-arity operand lists in the incremental mask update. -/

namespace Vive.Core.Check.Flow

def touches (op : Op) (i : Nat) :=
  refreshAll op ||
    op.foldOperands false (fun seen role k => seen || (changed role && k == i)) (fun seen _ => seen)

def Outside (op : Op) (s t : Live) := ∀ i, ¬touches op i → s[i]! = t[i]!

private def record (i : Nat) (r : IR.Role) (k : Nat) : StateM Bool Nat :=
  fun seen => (k,seen || (changed r && k == i))

private theorem traversal : touches op i = (refreshAll op || ((op.traverse (record i) pure).run false).2) := rfl

private theorem many (xs : List Nat) (role : IR.Role) (i : Nat) (start : Bool) :
    ((xs.mapM (record i role)).run start) = (xs, start || (changed role && xs.contains i)) := by
  induction xs generalizing start with
  | nil => change ([],start) = _; simp
  | cons x xs ih =>
    rw [List.mapM_cons]
    let next := start || (changed role && x == i)
    let v := (xs.mapM (record i role)).run next
    change (x :: v.1,v.2) = _
    dsimp only [v]
    rw [ih]
    cases flag : changed role <;> by_cases h : x = i <;> simp [List.contains_cons,next,flag,h,Ne.symm,Bool.or_assoc] <;> rw [beq_eq_false_iff_ne.mpr h] <;> rfl

private theorem runBind (a : StateM Bool α) (f : α → StateM Bool β) (b : Bool) :
    (a >>= f).run b = (f (a.run b).1).run (a.run b).2 := rfl

private theorem runMap (a : StateM Bool α) (f : α → β) (b : Bool) :
    (f <$> a).run b = (f (a.run b).1,(a.run b).2) := rfl

private theorem runPure (a : α) (b : Bool) : (pure a : StateM Bool α).run b = (a,b) := rfl

private theorem runRecord (i r k b) : (record i r k).run b = (k,b || (changed r && k == i)) := rfl

private theorem pureList (xs : List α) : (xs.mapM pure : StateM Bool (List α)) = pure xs := by
  simpa using List.mapM_pure (m := StateM Bool) (l := xs) (f := id)

local macro "fold" : tactic => `(tactic|
  simp [traversal,refreshAll,Operation.traverse,ScalarOp.traverse,runBind,runMap,runPure,runRecord,OpenArg.reads_state,many,pureList,changed])

@[simp] theorem touches_endLoans : touches (.endLoans xs) i = xs.contains i := by fold

@[simp] theorem touches_inject : touches (.inject d n xs) i = (d == i || xs.contains i) := by fold

@[simp] theorem touches_pack : touches (.pack d xs) i = (d == i || xs.contains i) := by fold

@[simp] theorem touches_unpack : touches (.unpack d xs) i = (d == i || xs.contains i) := by fold

@[simp] theorem touches_caseOf : touches (.caseOf d n xs loan) i = ((!loan && d == i) || xs.contains i) := by
  cases loan <;> fold

@[simp] theorem touches_table : touches (.host (.table d h rows)) i = (d == i) := by fold

@[simp] theorem touches_fromWords : touches (.fromWords d xs) i = (d == i) := by fold

@[simp] theorem touches_openScalar : touches (.openScalar d fn xs) i = (d == i) := by fold

@[simp] theorem touches_call : touches (.call n ts xs windows) i = xs.contains i := by fold

@[simp] theorem touches_scalar : touches (.scalar d expr) i = (d == i) := by
  cases expr <;> fold

@[simp] theorem touches_window : touches (.openWindow w) i = (w.dst == i) := by
  cases w; rename_i d src first size extra
  cases extra <;> fold <;> rfl

end Vive.Core.Check.Flow
