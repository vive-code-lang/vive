-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Headers.Normalize

/-! Progress and arithmetic annotations are removed at the argument
    position. Only their exact three-token spellings select a mode.
    The implicit arithmetic site follows the preceding name token. -/
namespace ViveProofs.Parser.Headers.Direct
open Vive.Surface (Token)
open Vive.Source (WordArithmetic)
open Vive.Surface.Frame.Logical (progressAt removeMarker modeAt? arithmeticAt arithmeticHeader argumentStart)

def Marker (ts : Array Token) (i : Nat) (mode : String) :=
  word ts i = some "[" ∧ word ts (i+1) = some mode ∧ word ts (i+2) = some "]"

theorem progress_iff : progressAt ts i ↔ Marker ts i "deadlock_free" := by
  simp only [progressAt,Marker,Bool.and_eq_true,word_test,and_assoc]

theorem removed (ts : Array Token) (i : Nat) :
    (removeMarker ts i).toList = ts.toList.take i ++ ts.toList.drop (i+3) := by
  simp [removeMarker]
  exact List.take_of_length_le (by simp)

theorem removed_sublist (ts : Array Token) (i : Nat) : (removeMarker ts i).toList.Sublist ts.toList := by
  rw [removed]
  have tail : (ts.toList.drop (i+3)).Sublist (ts.toList.drop i) := by
    rw [←List.drop_drop]
    apply List.drop_sublist
  simpa using (List.Sublist.refl (ts.toList.take i)).append tail

def Progress (ts : Array Token) (i : Nat) (out : Array Token) :=
  (Marker ts i "deadlock_free" ∧ removeMarker ts i = out) ∨ (¬ Marker ts i "deadlock_free" ∧ ts = out)

private theorem progress_eq : (if progressAt ts i then removeMarker ts i else ts) = out ↔ Progress ts i out := by
  unfold Progress
  by_cases given : Marker ts i "deadlock_free" <;> simp [progress_iff,given]

theorem Progress.sublist (h : Progress ts i out) : out.toList.Sublist ts.toList := by
  rcases h with ⟨_,rfl⟩ | ⟨_,rfl⟩
  · exact removed_sublist ts i
  · exact .refl _

def Select (ts : Array Token) (i : Nat) (m : WordArithmetic) :=
  ((word ts (i+1) = some "checked" ∧ m = .checked) ∨ (word ts (i+1) = some "wrapping" ∧ m = .wrapping)) ∧
    word ts (i+2) = some "]"

theorem select_iff : modeAt? ts i = some m ↔ Select ts i m := by
  unfold modeAt? Select word
  generalize (ts[i+1]?.map (·.text)) = mode
  generalize (ts[i+2]?.map (·.text)) = close
  cases m <;> split <;> simp_all

def modeName : WordArithmetic → String
  | .checked => "checked"
  | .wrapping => "wrapping"

theorem Select.marker (h : Select ts i m) (open_ : word ts i = some "[") : Marker ts i (modeName m) := by
  rcases h with ⟨⟨checked,rfl⟩ | ⟨wrap,rfl⟩,close⟩
  · exact ⟨open_,checked,close⟩
  · exact ⟨open_,wrap,close⟩

def column (ts : Array Token) (i : Nat) := ts[i-1]!.column + ts[i-1]!.text.length

def At (ts : Array Token) (i : Nat) (out : Array Token × Option WordArithmetic × Nat) :=
  match ts[i]? with
  | none => out = (ts,none,0)
  | some t =>
    if t.text = "[" then ∃ m, Select ts i m ∧ out = (removeMarker ts i,some m,0)
    else out = (ts,none,column ts i)

theorem at_iff : arithmeticAt path ts i = .ok out ↔ At ts i out := by
  unfold arithmeticAt At
  cases head : ts[i]? with
  | none => simp [Except.pure,pure,eq_comm]
  | some t =>
    by_cases op : t.text = "["
    · cases selected : modeAt? ts i <;>
        simp [op,selected,←select_iff,Vive.Surface.failAt,bind,Except.bind,pure,Except.pure]
      exact eq_comm
    · simp [op,column,pure,Except.pure]
      exact eq_comm

theorem At.sublist (h : At ts i out) : out.1.toList.Sublist ts.toList := by
  unfold At at h
  split at h
  · rw [h]; exact .refl _
  · split at h
    · obtain ⟨_,_,rfl⟩ := h
      exact removed_sublist ts i
    · rw [h]; exact .refl _

theorem At.explicit_ (h : At ts i (raw,some m,col)) : Marker ts i (modeName m) ∧ raw = removeMarker ts i ∧ col = 0 := by
  unfold At at h
  cases head : ts[i]? <;> simp [head] at h
  obtain ⟨op,_,sel,x,rfl,rfl⟩ := h
  exact ⟨sel.marker (by simp [word,head,op]),x,rfl⟩

def Arithmetic (ts : Array Token) (out : Array Token × Option WordArithmetic × Nat) :=
  ∃ i, Start ts i ∧ ∃ clean, Progress ts i clean ∧ At clean i out

theorem arithmetic_iff : arithmeticHeader path ts = .ok out ↔ Arithmetic ts out := by
  simp only [arithmeticHeader,at_iff,Arithmetic,←start_iff,←progress_eq,exists_eq_left']

theorem Arithmetic.sublist (h : Arithmetic ts out) : out.1.toList.Sublist ts.toList := by
  obtain ⟨_,_,_,first,last⟩ := h
  exact last.sublist.trans first.sublist

theorem Arithmetic.explicit_ (h : Arithmetic ts (raw,some m,col)) :
    ∃ i clean, Start ts i ∧ Progress ts i clean ∧ Marker clean i (modeName m) ∧ raw = removeMarker clean i ∧ col = 0 := by
  obtain ⟨_,at_,_,first,last⟩ := h
  exact ⟨_,_,at_,first,last.explicit_⟩

end ViveProofs.Parser.Headers.Direct
