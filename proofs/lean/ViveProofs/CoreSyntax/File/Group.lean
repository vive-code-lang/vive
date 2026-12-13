-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.File.Location
import ViveProofs.CoreSyntax.File.Open

/-! Consume a row of a physical Core document. Empty token lists
    disappear. An open block owns every subsequent instruction
    through its first standalone end marker. -/
namespace ViveProofs.CoreSyntax.File
open Vive.Source
open Rows (Row)
open Header (bind_iff)

def Draft.close (m : Module) : Draft := ⟨m,none⟩

def extended (owner : Declaration) (line : Line) : Declaration := {owner with body := owner.body.push line}

def Put (line : Line) (s z : Draft) : Prop :=
  if line.words = [] then s = z else match s.owner with
    | none => Open line s z
    | some d =>
      if line.words = ["end"] then ∃ m, Blocks.finishBlock s.module_ d = .ok m ∧ Draft.close m = z
      else s.opened (extended d line) = z

theorem add_iff (s : Blocks.State) :
    (∃ t, s.add {} line = .ok t ∧ draft t = z) ↔ Put line (draft s) z := by
  by_cases e : line.words = []
  · simp [Blocks.State.add,Put,e,pure,Except.pure]
  cases current : s.current with
  | none =>
    have lhs : s.add {} line = s.header {} line := by simp [Blocks.State.add,e,current]
    have rhs : Put line (draft s) z = Open line (draft s) z := by simp [Put,e,draft,current]
    rw [lhs,rhs,header_iff]
  | some d =>
    by_cases marker : line.words = ["end"]
    · cases done : Blocks.finishBlock s.result d <;>
        simp [Blocks.State.add,Put,marker,current,no_body_names,draft,done,Draft.close,pure,Except.pure,bind,Except.bind]
    · simp [Blocks.State.add,Put,e,marker,current,draft,Draft.opened,extended,pure,Except.pure,bind,Except.bind]

def ordinary (current : Option Declaration) (r : Row) :=
  !(current.any (fun d => d.words.head? == some "asm") && r.slice.trimLeft.front == '|')

def Words (current : Option Declaration) (r : Row) (ws : List String) :=
  if current.isNone then ∃ raw, Unicode.Sentence r.slice.toString.toList raw ∧ visibleHeader raw = ws
  else if ordinary current r then Unicode.Sentence r.slice.toString.toList ws
  else ws = ["|",Vive.Source.AssemblyText.text (r.slice.trimLeft.drop 1)]

def located (file : Option String) (r : Row) (ws : List String) : Line := ⟨r.number,.text ws,file,1⟩

theorem line_iff (auth : Authored text r) :
    Blocks.instruction current file r = line ↔ ∃ ws, Words current r ws ∧ line = located file r ws := by
  unfold Blocks.instruction Words ordinary
  cases current with
  | none => simp only [←auth.words]; simp [located,eq_comm]
  | some d =>
    cases h : (some d).any (fun p => p.words.head? == some "asm") && r.slice.trimLeft.front == '|' <;>
      simp only [h,←auth.words] <;> simp [located,eq_comm]

/-- An indented row requires an open block unless it contains no tokens. -/
def Margin (owner : Option Declaration) (r : Row) (words : List String) :=
  owner = none → r.slice.front.isWhitespace → words = []

theorem issueRow_iff (s : Blocks.State) :
    s.read types file r issue = .ok t ↔
      Margin s.current r (Blocks.instruction s.current file r).words ∧
        (issue (Blocks.instruction s.current file r) >>= s.add types) = .ok t := by
  unfold Blocks.State.read Margin
  generalize Blocks.instruction s.current file r = line
  by_cases h : s.current = none <;> by_cases ind : r.slice.front.isWhitespace <;>
    by_cases empty : line.words = [] <;> simp [h,ind,empty,Line.problem]

theorem readRow_iff (s : Blocks.State) :
    s.read types file r = .ok t ↔
      Margin s.current r (Blocks.instruction s.current file r).words ∧
        s.add types (Blocks.instruction s.current file r) = .ok t :=
  issueRow_iff s

def Transition (file : Option String) (r : Row) (s z : Draft) :=
  ∃ ws, Words s.owner r ws ∧ Margin s.owner r ws ∧ Put (located file r ws) s z

theorem transition_iff (auth : Authored text r) (s : Blocks.State) :
    (∃ t, s.read {} file r = .ok t ∧ draft t = z) ↔ Transition file r (draft s) z := by
  simp only [readRow_iff,and_assoc,exists_and_left,add_iff]
  constructor
  · intro h
    obtain ⟨ws,lex,row⟩ := (line_iff (current := s.current) (file := file) auth).mp rfl
    rw [row] at h
    exact ⟨ws,lex,h⟩
  · rintro ⟨_,lex,step⟩
    rw [(line_iff (current := s.current) (file := file) auth).mpr ⟨_,lex,rfl⟩]
    exact step

end ViveProofs.CoreSyntax.File
