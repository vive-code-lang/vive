-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Cursor

/-! A qualified reference consumes one name and every ensuing dot/name
    pair. Its spelling includes all the fields in source order. The returned
    token carries the site of the first name. -/

namespace ViveProofs.Parser
open Vive.Surface
open Pass.Recursion (loop)
open scoped Pass.Recursion

theorem token_advance (s : Cursor) (n : Nat) : token (advance s) n = token s (n+1) := by
  unfold token advance
  simp [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

/-- The maximal dotted suffix following the first name. -/
inductive Fields : Cursor → List Token → Cursor → Prop
  | stop (end_ : (token s).text ≠ ".") : Fields s [] s
  | cons (dot : (token s).text = ".") (field : Named (advance s) (token (advance s)).text)
      (tail : Fields (advance (advance s)) xs t) : Fields s (token (advance s) :: xs) t

theorem Fields.boundary (h : Fields s xs t) : (token t).text ≠ "." := by
  induction h with
  | stop end_ => exact end_
  | cons _ _ _ ih => exact ih

theorem Fields.endCursor (h : Fields s xs t) : t = {s with pos := s.pos + 2*xs.length} := by
  induction h with
  | stop => simp
  | cons _ _ _ ih =>
    rw [ih]
    simp [advance, Nat.mul_succ, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

/-- Recover a field, its separator and its lexical authority from their
    offsets relative to the start of the suffix. -/
theorem Fields.at (h : Fields s xs t) (inside : i < xs.length) :
    (token s (2*i)).text = "." ∧ token s (2*i+1) = xs[i] ∧ Named s xs[i].text := by
  induction h generalizing i with
  | stop => simp at inside
  | @cons s xs t dot field tail ih =>
    cases i with
    | zero => exact ⟨dot, (token_advance s 0).symm, field⟩
    | succ i =>
      have there := ih (i := i) (by simpa using inside)
      simp only [token_advance, Nat.mul_succ, Nat.add_assoc] at there ⊢
      exact there

def spelling (root : String) (fields : List Token) : String :=
  fields.foldl (fun text field => text ++ "." ++ field.text) root

def Path (s : Cursor) (n : Token) (t : Cursor) : Prop :=
  Named s (token s).text ∧ ∃ xs, Fields (advance s) xs t ∧
    n = {token s with text := spelling (token s).text xs}

theorem Path.site (h : Path s n t) : n.toSite = (token s).toSite := by
  obtain ⟨_, _, _, rfl⟩ := h
  rfl

theorem Path.boundary (h : Path s n t) : (token t).text ≠ "." := by
  obtain ⟨_, _, fields, _⟩ := h
  exact fields.boundary

theorem Fields.span (h : Fields s xs t) : Span s t := by
  induction h with
  | stop _ => exact .refl
  | cons _ _ _ ih => exact (Span.advance.trans .advance).trans ih

theorem Path.span (h : Path s n t) : Span s t ∧ s.pos < t.pos := by
  obtain ⟨_, _, fields, _⟩ := h
  rw [fields.endCursor]
  exact ⟨⟨rfl, by dsimp [advance]; omega⟩, by dsimp [advance]; omega⟩

def fieldStep (add : α → Token → α) (name : α) : Parse (ForInStep α) := do
  if ← accept "." then return .yield (add name (← identifier))
  return .done name

private theorem step_eq (add : α → Token → α) (name : α) : Reads (fieldStep add name) s result t ↔
    if (token s).text = "." then Named (advance s) (token (advance s)).text ∧
      result = .yield (add name (token (advance s))) ∧ t = advance (advance s)
    else result = .done name ∧ t = s := by
  simp only [fieldStep, reads_bind]
  by_cases dot : (token s).text = "." <;>
    simp [dot, and_assoc, exists_and_left] <;> simp [eq_comm, and_left_comm, and_comm, and_assoc]

private theorem steps_fields (add : α → Token → α) (h : Steps (fun name => Reads (fieldStep add name)) name s value t) :
    ∃ xs, Fields s xs t ∧ xs.foldl add name = value := by
  induction h with
  | done last =>
    have end_ := (step_eq add _).mp last
    split at end_
    · simp at end_
    · rename_i stop
      obtain ⟨same, rfl⟩ := end_
      exact ⟨[], .stop stop, (ForInStep.done.inj same).symm⟩
  | more first tail ih =>
    have begin := (step_eq add _).mp first
    split at begin
    · rename_i dot
      obtain ⟨field, same, rfl⟩ := begin
      cases ForInStep.yield.inj same
      obtain ⟨xs, rest, result⟩ := ih
      exact ⟨_, .cons dot field rest, result⟩
    · simp at begin

private theorem Fields.steps (h : Fields s xs t) (add : α → Token → α) (name : α) :
    Steps (fun first => Reads (fieldStep add first)) name s (xs.foldl add name) t := by
  induction h generalizing name with
  | stop end_ => exact .done ((step_eq add _).mpr (by simp [end_]))
  | cons dot field _ ih =>
    exact .more ((step_eq add _).mpr (by simp [dot, field])) (ih _)

theorem fieldLoop_iff (add : α → Token → α) : Reads (loop (fieldStep add) root) s value t ↔
    ∃ xs, Fields s xs t ∧ xs.foldl add root = value := by
  rw [loop_iff]
  exact ⟨steps_fields add,fun ⟨_,h,eq⟩ => eq ▸ h.steps add root⟩

theorem referenceFields_iff : Reads (referenceFields name) s value t ↔ ∃ xs, Fields s xs t ∧ spelling name xs = value := by
  let add := fun (s : String) (t : Token) => s ++ "." ++ t.text
  have eq : referenceFields name = loop (fieldStep add) name := by
    unfold referenceFields dottedFields fieldStep
    simp only [pure_bind,bind_pure]
    rfl
  rw [eq,fieldLoop_iff]
  rfl

theorem reference_iff : Reads reference s n t ↔ Path s n t := by
  simp only [reference,reads_bind,reads_identifier,referenceFields_iff,reads_pure]
  constructor
  · rintro ⟨_,_,⟨rfl,named,rfl⟩,_,_,⟨xs,fields,rfl⟩,rfl,rfl⟩
    exact ⟨named,xs,fields,rfl⟩
  · rintro ⟨named,xs,fields,rfl⟩
    exact ⟨_,_,⟨rfl,named,rfl⟩,_,_,⟨xs,fields,rfl⟩,rfl,rfl⟩

end ViveProofs.Parser
