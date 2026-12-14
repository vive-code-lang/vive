-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Frontend.Layouts
import ViveProofs.CoreSyntax.Body.Label
import ViveProofs.CoreSyntax.Layouts.Supplied

/-! Group expansion changes call operands. Source labels, addresses
    and all other commands survive exactly, including faults. -/
namespace ViveProofs.CoreSyntax.Layouts
open Vive.Source (Line statement)
open Vive.Frontend.Layouts (bindArguments bindPrefix bindInputs bindWords bindingLines)
open Vive.Core (Result)
open Body (Statement)

abbrev DirectCall := Call.Direct

theorem directCall_iff : Vive.Source.Call.direct w ↔ DirectCall w := Call.direct_iff

def Calling (op : String) := DirectCall op ∨ op ∈ ["fork","dispatch","taildispatch","parallel","edit.call","split.call","ranges.call","#window"]

private theorem not_fault : ¬Calling "fault" := by
  rintro ((h | ⟨_,e⟩) | h)
  · simp at h
  · cases e
  · simp at h

def Command (a b : List String) :=
  b = a ∨ ∃ name, Calling name ∧ a.head? = some name ∧ b.head? = some name

theorem Command.first (h : Command a b) : b.head? = a.head? := by
  rcases h with rfl | ⟨_,_,x,y⟩
  · rfl
  · exact y.trans x.symm

theorem Command.trans (h : Command a b) (g : Command b c) : Command a c := by
  rcases g with rfl | ⟨name,known,y,z⟩
  · exact h
  · exact .inr ⟨name,known,h.first.symm.trans y,z⟩

theorem Command.fault (h : Command a b) : b = ["fault"] ↔ a = ["fault"] := by
  rcases h with rfl | ⟨_,known,x,y⟩
  · rfl
  · constructor
    · rintro rfl; cases y; exact (not_fault known).elim
    · rintro rfl; cases x; exact (not_fault known).elim

theorem idle (no : ¬Calling op) : Vive.Frontend.Layouts.bindInputs frames names op ws = .ok ws := by
  have direct : ¬ Vive.Source.Call.direct op := fun h => no (.inl (directCall_iff.mp h))
  unfold Vive.Frontend.Layouts.bindInputs
  simp only [if_neg direct,pure_bind]
  split
  case h_4 =>
    have empty : Vive.Source.Targets.handlerVerbs.lookup op = none := by
      rw [List.lookup_eq_none_iff]
      simp_all [Calling,Vive.Source.Targets.handlerVerbs]
    have ordinary : op ≠ "#window" := fun eq => no (.inr (by simp [eq]))
    simp [Vive.Source.Targets.storageHandler?,ordinary,empty]
    rfl
  all_goals exact (no (.inr (by simp))).elim

theorem bind_command (h : bindWords frames names words = .ok out) : Command words out := by
  unfold bindWords at h
  cases words with
  | nil => cases h; exact .inl rfl
  | cons w ws =>
    obtain ⟨_,inputs,h⟩ := Result.bind_ok h
    cases h
    by_cases known : Calling w
    · exact .inr ⟨w,known,rfl,rfl⟩
    · rw [idle known] at inputs
      cases inputs
      exact .inl rfl

def attach (label : Option String) (words : List String) := (label.map (· ++ ":")).toList ++ words

theorem attach_label (s : Statement ws label a) (cmd : Command a b) : statement (attach label b) = (label,b) := by
  apply Body.statement_iff.mpr
  have first := cmd.first
  cases s with
  | empty => cases b with
    | nil => exact .empty
    | cons => cases first
  | unmarked plain =>
    cases b with
    | nil => cases first
    | cons y ys =>
      cases Option.some.inj first
      exact .unmarked plain
  | marked => exact .marked rfl

structure Authored (a b : Line) : Prop where
  number : b.number = a.number
  file : b.file = a.file
  column : b.column = a.column
  label : (statement b.words).1 = (statement a.words).1
  command : Command (statement a.words).2 (statement b.words).2

theorem Authored.refl (a : Line) : Authored a a := ⟨rfl,rfl,rfl,rfl,.inl rfl⟩

theorem Authored.trans (h : Authored a b) (g : Authored b c) : Authored a c :=
  ⟨g.number.trans h.number,g.file.trans h.file,g.column.trans h.column,g.label.trans h.label,h.command.trans g.command⟩

section
open Vive
attribute [local simp] pure Except.pure bind Except.bind

private abbrev Plain (ws : List String) := ws.any (Source.hasMarker · '%') = false

private theorem plainArguments (plain : Plain args) :
    bindArguments fs file args = .ok args := by
  unfold bindArguments FrameSyntax.cutTokens
  induction args with
  | nil => rfl
  | cons w ws ih =>
    simp only [Plain,List.any_cons,Bool.or_eq_false_iff] at plain
    have same : Source.frameMarker fs.names w = w := by simp [Source.frameMarker,plain.1]
    rw [List.flatMapM_cons,same,ih plain.2]
    simp [FrameSyntax.cutPart,plain.1]

private theorem plainAppend (h : Plain (xs ++ ys)) : Plain xs ∧ Plain ys := by
  simpa only [Plain,List.any_append,Bool.or_eq_false_iff] using h

private theorem plainDrop (h : Plain xs) (n : Nat) : Plain (xs.drop n) :=
  (plainAppend (xs := xs.take n) (by rwa [List.take_append_drop])).2

private theorem plainPair (h : Plain words) (keep : String → Bool) :
    Plain (words.takeWhile keep) ∧ Plain (words.dropWhile keep) :=
  plainAppend (by rwa [List.takeWhile_append_dropWhile])

private theorem plainPrefix (h : Plain words) : bindPrefix fs file op words = .ok words := by
  simp [bindPrefix,span_eq,plainArguments (plainPair h op).1]

private theorem plainTail (h : Plain (head :: tail)) : Plain tail :=
  (plainAppend (xs := [head]) h).2

private theorem plainInputs (h : Plain (words.drop 1)) : bindInputs fs file op words = .ok words := by
  unfold bindInputs
  simp only [pure_bind]
  split
  · cases words with
    | nil => rfl
    | cons x xs => change Plain xs at h; simp [plainPrefix h]
  split
  · simp [plainPrefix (plainTail (plainTail h))]
  · rw [span_eq]
    split
    · rename_i eq
      dsimp only at eq ⊢
      have parts := plainPair (plainTail h) (· != "with")
      rw [eq] at parts
      simp [plainPrefix (plainTail parts.2)]
      rw [← eq,List.takeWhile_append_dropWhile]
    · rfl
  · rw [span_eq]
    split
    · rename_i eq
      dsimp only at eq ⊢
      simp only [List.drop_succ_cons,List.drop_zero] at h
      have parts := plainPair h (· != "|")
      rw [eq] at parts
      simp [plainArguments parts.1,plainPrefix (plainTail (plainTail parts.2))]
      rw [← eq,List.takeWhile_append_dropWhile]
    · rfl
  split
  · rfl
  · rename_i handler _
    have tail : Plain (words.drop (3+handler.extraBounds)) := by
      simpa only [List.drop_drop,←Nat.add_assoc] using plainDrop h (2+handler.extraBounds)
    simp [plainPrefix tail]

private theorem plainWords (h : Plain (words.drop 2)) : bindWords fs file words = .ok words := by
  cases words with
  | nil => rfl
  | cons op rest => simp [bindWords,plainInputs h]

end

private theorem plainStatement (shape : statement ws = (label,args)) (plain : Plain (ws.drop 2)) :
    Plain (args.drop 2) := by
  rw [←Body.parts shape] at plain
  cases label with
  | none => exact plain
  | some n =>
    change Plain (args.drop 1) at plain
    simpa only [List.drop_drop] using plainDrop plain 1

theorem textual {a : Line} (input : a.content = .text ts) (h : bindingLines frames names a = .ok b) :
    ∃ ws, bindWords frames names (statement a.words).2 = .ok ws ∧
      b.words = attach (statement a.words).1 ws ∧ b.number = a.number ∧ b.file = a.file ∧ b.column = a.column := by
  unfold bindingLines at h
  simp only [input,pure_bind] at h
  have words : a.words = ts := by simp [Line.words,input,Vive.Source.Instruction.words]
  rw [←words,hasFrameMarker_eq] at h
  cases found : (a.words.drop 2).any (Vive.Source.hasMarker · '%')
  · simp [found,pure,Except.pure] at h
    subst b
    exact ⟨_,plainWords (plainStatement rfl found),(Body.parts rfl).symm,rfl,rfl,rfl⟩
  simp only [found,Bool.not_true,Bool.false_eq_true,↓reduceIte,pure_bind] at h
  obtain ⟨result,r,h⟩ := Result.bind_ok h
  cases result with
  | some c =>
    cases h
    have spec := produced r
    refine ⟨_,spec.spelling,?_,rfl,rfl,rfl⟩
    rw [←spec.1]; rfl
  | none =>
    obtain ⟨ws,read,h⟩ := Result.bind_ok h
    cases h
    exact ⟨ws,read,rfl,rfl,rfl,rfl⟩

theorem binding (h : bindingLines frames names a = .ok b) : Authored a b := by
  cases form : a.content with
  | supplied c =>
    simp [bindingLines,form,pure,Except.pure] at h
    cases h; exact .refl _
  | invoke c =>
    unfold bindingLines at h
    simp only [form] at h
    obtain ⟨_,_,h⟩ := Result.bind_ok h
    cases h
    refine ⟨rfl,rfl,rfl,?_,?_⟩
    all_goals
      simp only [Line.words,form,Vive.Source.Instruction.words,Body.statement_plain (w := "call") (by decide)]
    exact .inr ⟨"call", by simp [Calling,DirectCall,Call.Direct],rfl,rfl⟩
  | text =>
    obtain ⟨ws,bind,words,n,f,col⟩ := textual form h
    have cmd := bind_command bind
    have src := Body.statement_iff.mp (rfl : statement a.words = ((statement a.words).1,(statement a.words).2))
    have join : statement (attach (statement a.words).1 ws) = ((statement a.words).1,ws) := attach_label src cmd
    refine ⟨n,f,col,?_,?_⟩
    · rw [words,join]
    · rwa [words,join]

end ViveProofs.CoreSyntax.Layouts
