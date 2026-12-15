-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.Operations
import Vive.Surface.Frame.ResidentRows
import Vive.Frontend.Layouts.Groups
import ViveProofs.Effects.Package.Labels
import ViveProofs.Parser.Pass

/-! Which storage arguments can become temporary word slots?
    The declaration and the call can group their arguments differently. -/
namespace ViveProofs.Surface.StorageInputs
open ViveProofs.Parser (reads_bind reads_pure)
open Vive Vive.Surface Vive.Surface.Frame Vive.Source
open Frontend.Layouts

private theorem expanded (known : handlerReads.input c xs i = true)
    (read : xs.mapM (entryField frames (some path)) = .ok parts) :
    handlerReads.input c (parts.flatMap Prod.snd) i = true := by
  induction xs generalizing parts i with
  | nil => contradiction
  | cons x xs ih =>
    rw [List.mapM_cons] at read
    obtain ⟨_,head,more⟩ := Core.Result.bind_ok read
    obtain ⟨rest,tail,done⟩ := Core.Result.bind_ok more
    cases done
    cases x with
    | group _ => contradiction
    | capability _ => cases head; exact ih (parts:=rest) known tail
    | slot _ =>
      cases head
      cases i with
      | zero => exact known
      | succ j => exact ih (parts:=rest) (i:=j) known tail

private theorem grouped_input (known : handlerReads.input c p.frame.entry i = true)
    (run : groups frames origin p = .ok (q,key)) :
    handlerReads.input c q.frame.entry i = true ∧ q.frame.logical = p.frame.logical := by
  by_cases group : grouped p.frame <;> simp only [groups,group,↓reduceIte,pure_bind] at run
  · obtain ⟨_,read,run⟩ := Core.Result.bind_ok run
    repeat' obtain ⟨_,_,run⟩ := Core.Result.bind_ok run
    cases run
    exact ⟨expanded known read,rfl⟩
  · cases run; exact ⟨known,rfl⟩

private theorem declared (c : Callable) (known : handlerReads.input c xs i = true) :
    ∃ f, ({c.frame with entry := xs}).formals[i]? = some f ∧ (c.mode f = .read ∨ c.mode f = .value) := by
  induction xs generalizing i with
  | nil => contradiction
  | cons x xs ih =>
    cases x with
    | group _ => contradiction
    | capability _ => exact ih known
    | slot f =>
      cases i with
      | zero =>
        refine ⟨f,rfl,?_⟩
        cases mode : c.mode f <;> simp_all [handlerReads.input]
      | succ i => exact ih (i:=i) known

/-- Bounds precede the worker's state arguments. The physical
    declaration has one or two receivers in their place. -/
def InputRole (kind : Targets.HandlerKind) (c : Callable) (i : Nat) :=
  i < 1 + kind.extraBounds ∨
  ∃ f, c.frame.formals[kind.roles + (i - (1 + kind.extraBounds))]? = some f ∧
    (c.mode f = .read ∨ c.mode f = .value)

private theorem handlerReads_layout (c : Callable) (kind : Targets.HandlerKind)
    (called : c.frame = p.frame) (layout : groups frames origin p = .ok (q,key))
    (allow : handlerReads kind (some c) i = true) : InputRole kind {c with frame:=q.frame} i := by
  cases Bool.or_eq_true_iff.mp allow with
  | inl h => exact .inl (of_decide_eq_true h)
  | inr h =>
    have known : handlerReads.input c p.frame.entry (kind.roles + (i - (1 + kind.extraBounds))) = true :=
      called ▸ h
    obtain ⟨input,logical⟩ := grouped_input known layout
    obtain ⟨f,pos,mode⟩ := declared c input
    rw [←called] at logical
    exact .inr ⟨f,pos,by simpa [Callable.mode,logical] using mode⟩

/-- Substitutions respect physical positions. Grants remain intact
    and the first actual frame group keeps the whole remaining row. -/
def Staged (eligible : Nat → Prop) : Nat → List String → List String → Prop
  | _, [], [] => True
  | i, x :: xs, y :: ys =>
    if hasMarker x '%' then x :: xs = y :: ys
    else if hasMarker x '@' then x = y ∧ Staged eligible i xs ys
    else (x = y ∨ eligible i ∧ ∃ n, Core.wordLiteral? x = .ok (some n)) ∧ Staged eligible (i+1) xs ys
  | _, _, _ => False

private theorem capture_staged {reads : Nat → Bool} {eligible : Nat → Prop}
    (capture : String → Option Nat → Compile String)
    (safe : ∀ i, reads i = true → eligible i)
    (run : (handlerWords.go capture reads i saved rev args) s = .ok out done) :
    ∃ actual, out = rev.reverse ++ actual ∧ Staged eligible i args actual := by
  induction args generalizing i saved rev s with
  | nil => cases run; exact ⟨[], by simp, True.intro⟩
  | cons src xs ih =>
    rw [handlerWords.go.eq_2] at run
    split at run
    · rename_i group
      cases run
      exact ⟨_,List.reverseAux_eq_append, by simp [Staged,group]⟩
    · rename_i single
      split at run
      · rename_i grant
        obtain ⟨ys,eq,tail⟩ := ih run
        exact ⟨src::ys, by simpa using eq, by simp [Staged,single,grant,tail]⟩
      · rename_i slot
        have next (arg) (role : src = arg ∨ eligible i ∧ ∃ n, Core.wordLiteral? src = .ok (some n))
            (regs st) (run : (handlerWords.go capture reads (i+1) regs (arg::rev) xs) st = .ok out done) :
            ∃ actual, out = rev.reverse ++ actual ∧ Staged eligible i (src::xs) actual := by
          obtain ⟨ys,eq,tail⟩ := ih run
          exact ⟨arg::ys, by simpa using eq, by simp [Staged,single,slot,role,tail]⟩
        obtain ⟨val,_,picked,run⟩ := (reads_bind _ _).mp run
        cases read : Core.wordLiteral? src <;> rw [read] at picked
        · contradiction
        · cases picked
          cases val with
          | none => exact next src (.inl rfl) saved s run
          | some n =>
            cases permit : reads i <;> simp only [Option.filter,permit,↓reduceIte] at run
            · exact next src (.inl rfl) saved s run
            · have role := safe i permit
              cases found : saved.lookup n <;> simp only [found] at run
              · obtain ⟨_,_,_,run⟩ := (reads_bind _ _).mp run
                exact next _ (.inr ⟨role,n,read⟩) _ _ run
              · exact next _ (.inr ⟨role,n,read⟩) _ _ run

/-- Lift a rule for individual positions to the emitted operation. -/
theorem staged (safe : ∀ i, reads i = true → eligible i)
    (run : handlerCall site verb target owner args reads s = .ok out done) :
    ∃ xs, out = verb :: target :: owner :: xs ∧ Staged eligible 0 args xs := by
  obtain ⟨_,_,success,finish⟩ := (reads_bind _ _).mp run
  obtain ⟨rfl,_⟩ := (reads_pure _).mp finish
  obtain ⟨_,equal,allowed⟩ := capture_staged (@captureWord site) safe success
  exact ⟨_,rfl,equal ▸ allowed⟩

/-- Literal substitution in a declared handler respects the order of
    physical slots even when Core expands a named frame group. -/
theorem handler (kind : Targets.HandlerKind) (c : Callable)
    (called : c.frame = p.frame) (layout : groups frames origin p = .ok (q,key))
    (run : handlerCall site verb target owner args (handlerReads kind (some c)) s = .ok out done) :
    ∃ xs, out = verb :: target :: owner :: xs ∧ Staged (InputRole kind {c with frame:=q.frame}) 0 args xs :=
  staged (fun _ => handlerReads_layout c kind called layout) run

/-- The editor borrows detached values as read-only slots. A trailing
    grant contributes no storage and does not affect the slot number. -/
private theorem borrowed {i : Nat} (sig : Signature) (slots : List Formal) (tail : List Field)
    (read : slots[i]?.any (fun f => f.mode matches .read | .value) = true) :
    i ∈ ({sig with entry := slots.map relaySlot ++ tail}).requiredReadOnly := by
  have at_ : ∃ f, ({sig with entry := slots.map relaySlot ++ tail}).formals[i]? = some f ∧ f.mode = .read := by
    induction slots generalizing i with
    | nil => contradiction
    | cons f fs ih =>
      cases i with
      | succ j => exact ih (i:=j) read
      | zero =>
        refine ⟨_,rfl,?_⟩
        cases e : f.mode <;> simp_all [Formal.byValue]
  obtain ⟨f,found,mode⟩ := at_
  have listed : ({sig with entry := slots.map relaySlot ++ tail}).formals.zipIdx[i]? = some (f,i) := by
    rw [List.getElem?_zipIdx,found,Nat.zero_add]
    rfl
  exact List.mem_filterMap.mpr ⟨_,List.mem_of_getElem? listed,by simp [mode]⟩

private theorem relabel_readonly (s : Signature) (rename : String → String) :
    (s.relabel rename).requiredReadOnly = s.requiredReadOnly := by
  unfold Signature.requiredReadOnly
  rw [Effects.Package.relabel_formals,List.zipIdx_map,List.filterMap_map]
  rfl

/-- An indexed editor may substitute a literal only for the index or
    a slot the generated worker requires to be read-only. -/
theorem editor (frame : ResidentFrame) (c : Callable)
    (run : handlerCall site "edit.call" target owner args frame.reads s = .ok out done) :
    ∃ xs, out = "edit.call" :: target :: owner :: xs ∧
      Staged (fun i => i = 0 ∨ i ∈ (frame.signature c).requiredReadOnly) 0 args xs := by
  apply staged _ run
  intro i permit
  cases Bool.or_eq_true_iff.mp permit with
  | inl bound => exact .inl (of_decide_eq_true bound)
  | inr read =>
    refine .inr ?_
    dsimp only [ResidentFrame.signature]
    split
    · exact borrowed c.frame _ _ read
    · rw [relabel_readonly]
      exact borrowed c.frame _ _ read

end ViveProofs.Surface.StorageInputs
