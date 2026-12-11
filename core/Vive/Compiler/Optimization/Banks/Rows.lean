-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Scheduler.Execution

/-! The scheduler materializes a bank's current value from its frame
slot before every bank operation. Across scheduler steps compare the
bank identity, next allocation epoch and saved words. The public
receipt list is computed from the final world's release history. -/
namespace Vive.Compiler.Optimization.Banks
open Core Reference Scheduler
abbrev Rows := Array System.Row

structure Identity where
  bank : Nat
  next : Nat
  saved : List UInt64

def key (r : System.Row) : Identity := ⟨r.bank,r.next,r.saved⟩
abbrev keys (rs : Rows) := rs.toList.map key

def push (v : UInt64) (k : Identity) := {k with saved := v :: k.saved}
def pop (k : Identity) := {k with saved := k.saved.drop 1}

private instance : Inhabited System.Row := ⟨System.Row.empty 0⟩

theorem read_key {d : Nat} (h : keys ls = keys rs) : key ls[d]! = key rs[d]! := by
  have check := congrArg (fun rows : List Identity => rows[d]?) h
  simp only [keys,List.getElem?_map,Array.getElem?_toList] at check
  cases l : ls[d]? <;> cases r : rs[d]? <;> simp [l,r] at check
  all_goals simp [Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,l,r,check]

theorem keys_physical (s : Slots) (rs : Rows) : (physical s rs).map key = keys rs := by
  apply List.ext_getElem (by simp [physical])
  intro i b c
  simp only [physical,keys,List.getElem_map,List.getElem_zipIdx]
  split <;> rfl

variable {s : Slots} {rows : Rows} {x : Arg} {i : Nat}

theorem reads (width : s.size = rows.size) : x.eval (physical s rows) = (readArg s x).toOption := by
  cases x with
  | lit v => rfl
  | reg i =>
    by_cases inside : i < s.size
    · have bound : i < (physical s rows).length := by simpa [physical,←width] using inside
      rw [IR.Arg.eval,System.getWord?,getElem?_pos (physical s rows) i bound]
      simp only [physical,List.getElem_map,List.getElem_zipIdx,Nat.zero_add,readArg,liveAt,
        getElem!_pos s i inside,getElem?_pos s i inside]
      cases s[i] with
      | none => rfl
      | some v => cases v <;> rfl
    · have bound : ¬ i < (physical s rows).length := by simpa [physical,←width] using inside
      rw [IR.Arg.eval,System.getWord?,getElem?_neg (physical s rows) i bound,readArg,liveAt,getElem?_neg s i inside]
      rfl

theorem keys_word (x : System.State) (i : Nat) (v : UInt64) : (System.putWord x i v).map key = x.map key := by
  induction x generalizing i with
  | nil => simp [System.putWord]
  | cons a xs ih =>
    cases i
    · rfl
    · exact congrArg (key a :: ·) (ih _)

def afterSave (s : Slots) (rows : Rows) (i : Nat) (v : UInt64) :=
  ((physical s rows).modify i (·.save v)).toArray

theorem saved_keys : keys (afterSave s rows i v) = (keys rows).modify i (push v) := by
  unfold afterSave
  rw [←keys_physical s rows]
  unfold keys
  rw [Array.toArray_toList]
  generalize physical s rows = xs
  induction xs generalizing i with
  | nil => simp
  | cons h t ih =>
    cases i
    · rfl
    · exact congrArg (key h :: ·) (ih (i := _))

private theorem modify_at {xs : List α} (h : xs[i]? = some v) (f : α → α) :
    xs.modify i f = xs.set i (f v) := by
  induction xs generalizing i with
  | nil => simp at h
  | cons x xs ih =>
    cases i
    · cases h; rfl
    · exact congrArg (x :: ·) (ih h)

theorem save (hit : i < rows.size) (width : s.size = rows.size) :
    System.exec (.save i x) (physical s rows) branch =
      (readArg s x).toOption.map (fun v => (true,(afterSave s rows i v).toList)) := by
  have bound : i < (physical s rows).length := by simpa [physical]
  have index := getElem?_pos (physical s rows) i bound
  simp only [System.exec,index,reads width]
  cases (readArg s x).toOption <;> simp [afterSave,modify_at index]

def restored (s : Slots) (rows : Rows) (dst i : Nat) (v : UInt64) :=
  (System.putWord ((physical s rows).modify i (fun r => {r with saved := r.saved.drop 1})) dst v).toArray

theorem restored_keys : keys (restored s rows d i v) = (keys rows).modify i pop := by
  unfold restored
  rw [←keys_physical s rows]
  unfold keys
  rw [Array.toArray_toList,keys_word]
  generalize physical s rows = xs
  induction xs generalizing i with
  | nil => simp
  | cons h t ih =>
    cases i
    · rfl
    · exact congrArg (key h :: ·) (ih (i := _))

theorem restore (hit : (keys rows)[i]? = some k) :
    System.exec (.restore d i) (physical s rows) branch =
      some (match k.saved with
        | [] => (false,physical s rows)
        | v :: _ => (true,(restored s rows d i v).toList)) := by
  rw [←keys_physical s rows,List.getElem?_map] at hit
  obtain ⟨row,found,rfl⟩ := Option.map_eq_some'.mp hit
  cases saved : row.saved <;> simp [System.exec,found,System.Row.restore?,key,saved,restored,modify_at found]

theorem restored_value (bound : d < rows.size) :
    ∃ row, (restored s rows d i v)[d]? = some row ∧ row.val = .word v := by
  unfold restored
  generalize ys : (physical s rows).modify i _ = xs
  have inside : d < xs.length := by simpa [←ys,physical] using bound
  rw [List.getElem?_toArray,System.putWord,List.getElem?_modify_eq,getElem?_pos xs d inside]
  exact ⟨_,rfl,rfl⟩

end Vive.Compiler.Optimization.Banks
