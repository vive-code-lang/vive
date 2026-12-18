-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Headers.Normalize

/-! Progress and arithmetic annotations are removed at the argument
    position. The optional ambient token belongs inside the policy pin.
    The implicit arithmetic site follows the preceding name token. -/
namespace ViveProofs.Parser.Headers.Direct
open Vive.Surface (Token)
open Vive.Source (ArithmeticMode)
open Vive.Surface.Frame.Logical (progressAt removeMarker modeAt? arithmeticAt argumentStart)

def Marker (ts : Array Token) (i : Nat) (mode : String) :=
  word ts i = some "[" ∧ word ts (i+1) = some mode ∧ word ts (i+2) = some "]"

theorem progress_iff : progressAt ts i ↔ Marker ts i "deadlock_free" := by
  simp only [progressAt,Marker,Bool.and_eq_true,word_test,and_assoc]

theorem removed (ts : Array Token) (i size : Nat) :
    (removeMarker ts i size).toList = ts.toList.take i ++ ts.toList.drop (i+size) := by
  simp [removeMarker]
  exact List.take_of_length_le (by simp)

theorem removed_sublist (ts : Array Token) (i size : Nat) : (removeMarker ts i size).toList.Sublist ts.toList := by
  rw [removed]
  have tail : (ts.toList.drop (i+size)).Sublist (ts.toList.drop i) := by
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
  · exact removed_sublist ts i _
  · exact .refl _

def Select (ts : Array Token) (i : Nat) (m : ArithmeticMode) :=
  ((word ts (i+1) = some "checked" ∧ m.word = .checked) ∨
   (word ts (i+1) = some "wrapping" ∧ m.word = .wrapping) ∨
   (word ts (i+1) = some "trap" ∧ m.word = .trap)) ∧
  ((word ts (i+2) = some "]" ∧ m.ambient = false) ∨
   (word ts (i+2) = some "ambient" ∧ word ts (i+3) = some "]" ∧ m.ambient = true))

theorem select_iff : modeAt? ts i = some m ↔ Select ts i m := by
  unfold modeAt? Select word
  generalize (ts[i+1]?.map (·.text)) = mode
  generalize (ts[i+2]?.map (·.text)) = after
  generalize (ts[i+3]?.map (·.text)) = close
  cases mode <;> cases after <;> cases m <;> simp
  split <;> simp_all [ArithmeticMode.read?] <;> split <;> simp_all [eq_comm, and_left_comm]

def ModeMarker (ts : Array Token) (i : Nat) (m : ArithmeticMode) :=
  word ts i = some "[" ∧ Select ts i m

def column (ts : Array Token) (i : Nat) := ts[i-1]!.endColumn

def At (ts : Array Token) (i : Nat) (out : Array Token × Option ArithmeticMode × Nat) :=
  match ts[i]? with
  | none => out = (ts,none,0)
  | some t =>
    if t.text = "[" then ∃ m, (Select ts i m ∧ ts.all (·.lexical) i (i+(3+m.ambient.toNat))) ∧ out = (removeMarker ts i (3+m.ambient.toNat),some m,0)
    else out = (ts,none,column ts i)

theorem at_iff : arithmeticAt path ts i = .ok out ↔ At ts i out := by
  unfold arithmeticAt At
  cases head : ts[i]? with
  | none => simp [Except.pure,pure,eq_comm]
  | some t =>
    by_cases op : t.text = "["
    · cases selected : modeAt? ts i <;>
        simp [op,selected,←select_iff,Vive.Surface.failAt,bind,Except.bind,pure,Except.pure]
      split <;> rename_i h <;> simp [and_assoc,exists_eq_left',h] <;> exact eq_comm
    · simp [op,column,pure,Except.pure]
      exact eq_comm

theorem At.sublist (h : At ts i out) : out.1.toList.Sublist ts.toList := by
  unfold At at h
  split at h
  · rw [h]; exact .refl _
  · split at h
    · obtain ⟨_,_,rfl⟩ := h
      exact removed_sublist ts i _
    · rw [h]; exact .refl _

theorem At.explicit_ (h : At ts i (raw,some m,col)) : ModeMarker ts i m ∧ raw = removeMarker ts i (3+m.ambient.toNat) ∧ col = 0 := by
  unfold At at h
  cases head : ts[i]? <;> simp [head] at h
  obtain ⟨op,_,sel,x,rfl,rfl⟩ := h
  exact ⟨⟨by simp [word,head,op],sel.1⟩,x,rfl⟩

def Arithmetic (ts : Array Token) (out : Array Token × Option ArithmeticMode × Nat) :=
  ∃ i, Start ts i ∧ ∃ clean, Progress ts i clean ∧ At clean i out

theorem arithmetic_iff :
    (let i := argumentStart ts
     arithmeticAt path (if progressAt ts i then removeMarker ts i else ts) i) = .ok out ↔ Arithmetic ts out := by
  simp only [at_iff,Arithmetic,←start_iff,←progress_eq,exists_eq_left']

theorem Arithmetic.sublist (h : Arithmetic ts out) : out.1.toList.Sublist ts.toList := by
  obtain ⟨_,_,_,first,last⟩ := h
  exact last.sublist.trans first.sublist

theorem Arithmetic.explicit_ (h : Arithmetic ts (raw,some m,col)) :
    ∃ i clean, Start ts i ∧ Progress ts i clean ∧ ModeMarker clean i m ∧ raw = removeMarker clean i (3+m.ambient.toNat) ∧ col = 0 := by
  obtain ⟨_,at_,_,first,last⟩ := h
  exact ⟨_,_,at_,first,last.explicit_⟩

end ViveProofs.Parser.Headers.Direct
