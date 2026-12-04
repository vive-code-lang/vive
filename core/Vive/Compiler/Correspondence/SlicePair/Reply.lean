-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.SlicePair.Preflight
import Vive.Compiler.Correspondence.Framed.EditCall.Stable

/-! Child positions are preserved across ordinary callback returns.
    Check a closed set of forwarded scalar formals to prove this
    even through recursive and nested grants. -/
namespace Vive.Compiler.Correspondence.SlicePair
open Core Reference Library
open Framed.EditCall.Literals (Closed permits unchanged)
variable {k : Kind} {n : Nat}

def keeps (p : Checked) (q : CheckedProc) (i : Nat) :=
  let fs := ScalarInputs.forwardingPlan p (q.decl.name,i)
  Closed p fs && q.code.all (permits fs i)

def Worker.preserves (w : Worker k n p q) := (List.range k.send.length).all fun i => keeps p w.handler (i+1)

theorem Input.count (x : Input) : (x.send k).length = k.send.length := by cases k <;> rfl

theorem size (head : Option Reference.Value) (coords : List UInt64) (extra : Fields) (n : Nat) :
    (frame head coords extra n).size = coords.length+n+1 := by simp [frame]

theorem coordinate (i : Nat) (xs : List UInt64) (hit : i < xs.length) :
    (frame v xs ys n)[i+1]? = some (some (.word xs[i])) := by simp [frame,List.getElem?_append,hit]

def Answer.read (out : Slots) (len : Nat) := Answer.mk out[0]! (fun i => out[len+i+1]!)

private theorem prefix_ (xs : List UInt64) {s : Slots} (fits : xs.length+n+1 ≤ s.size)
    (get : ∀ i, (h : i < xs.length) → s[i+1]? = some (some (.word xs[i]))) :
    Prefix (frame s[0]! xs (fun i => s[xs.length+i+1]!) n) s := by
  unfold Prefix
  rw [size]
  simp only [frame,List.toList_toArray,List.cons_append]
  apply List.ext_getElem
  · simp [Nat.min_eq_left fits]
  intro i bound rest
  have valid : i < s.size := by simp only [List.length_take,Array.length_toList] at bound; omega
  cases i with
  | zero => simp [getElem!_pos s 0 valid]
  | succ j =>
    by_cases member : j < xs.length
    · have hold := (List.getElem?_eq_some_iff.mp (by simpa only [Array.getElem?_toList] using get j member : s.toList[j+1]? = some (some (.word xs[j])))).2
      simp [List.getElem_append,member,hold]
    · have sum : xs.length + (j-xs.length) = j := by omega
      simp [List.getElem_append,member,sum,getElem!_pos s (j+1) valid]

theorem Worker.reply (w : Worker k n p q) (h : w.preserves) (x : Input)
    (run : Provider.Execution p x.policy oracle (Machine.frame w.handler (x.dispatch k n)) [] x.mem host (.returned ok slots) after final) :
    Prefix ((Answer.read slots (x.send k).length).reply x k n) slots := by
  have free : Provider.Supplies p oracle (fun _ _ _ _ => True) := by unfold Provider.Supplies; intros; trivial
  obtain ⟨pc,past,_⟩ := run.history free
  apply prefix_
  · rw [past.frame_size]
    simp only [entrySlots,Array.size_append,Input.dispatch,size]
    omega
  · intro i index
    have inside : i+1 < (x.dispatch k n).size := by simp only [Input.dispatch,size]; omega
    have all := List.all_eq_true.mp h i (List.mem_range.mpr (x.count ▸ index))
    obtain ⟨valid,closed⟩ := Bool.and_eq_true_iff.mp all
    rw [unchanged valid past _ closed,entrySlots,Array.getElem?_append_left inside]
    exact coordinate _ _ index

end Vive.Compiler.Correspondence.SlicePair
