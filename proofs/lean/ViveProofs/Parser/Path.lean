-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Cursor
import ViveProofs.Grammar.Identifier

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
inductive Links (allowed : Cursor → String → Prop) : Cursor → List Token → Cursor → Prop
  | stop (end_ : (token s).text ≠ ".") : Links allowed s [] s
  | cons (dot : (token s).text = ".") (field : allowed (advance s) (token (advance s)).text)
      (tail : Links allowed (advance (advance s)) xs t) : Links allowed s (token (advance s) :: xs) t

theorem Links.boundary (h : Links allowed s xs t) : (token t).text ≠ "." := by
  induction h with
  | stop end_ => exact end_
  | cons _ _ _ ih => exact ih

theorem Links.endCursor (h : Links allowed s xs t) : t = {s with pos := s.pos + 2*xs.length} := by
  induction h with
  | stop => simp
  | cons _ _ _ ih =>
    rw [ih]
    simp [advance, Nat.mul_succ, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

/-- Recover a field, its separator and its lexical authority from their
    offsets relative to the start of the suffix. -/
theorem Links.at (h : Links allowed s xs t) (inside : i < xs.length) :
    (token s (2*i)).text = "." ∧ token s (2*i+1) = xs[i] ∧ allowed {s with pos := s.pos + 2*i+1} xs[i].text := by
  induction h generalizing i with
  | stop => simp at inside
  | @cons s xs t dot field tail ih =>
    cases i with
    | zero => exact ⟨dot, (token_advance s 0).symm, field⟩
    | succ i =>
      have there := ih (i := i) (by simpa using inside)
      simp only [token_advance, Nat.mul_succ, Nat.add_assoc] at there ⊢
      refine ⟨there.1,there.2.1,?_⟩
      rw [show s.pos + (2*i+(2+1)) = (advance (advance s)).pos + (2*i+1) by dsimp [advance]; omega]
      exact there.2.2

abbrev Fields := Links Named
abbrev DeclaredFields := Links (fun _ name => validName name)

def spelling (root : String) (fields : List Token) : String :=
  fields.foldl (fun text field => text ++ "." ++ field.text) root

theorem Links.span (h : Links allowed s xs t) : Span s t := by
  induction h with
  | stop _ => exact .refl
  | cons _ _ _ ih => exact (Span.advance.trans .advance).trans ih

def fieldStep (read : Parse Token) (add : α → Token → α) (name : α) : Parse (ForInStep α) := do
  if ← accept "." then return .yield (add name (← read))
  return .done name

def ReaderOf (read : Parse Token) (allowed : Cursor → String → Prop) :=
  ∀ s n t, Reads read s n t ↔ token s = n ∧ allowed s n.text ∧ advance s = t

variable {read : Parse Token}

private theorem step_eq (keys : ReaderOf read allowed) (add : α → Token → α) (name : α) : Reads (fieldStep read add name) s result t ↔
    if (token s).text = "." then allowed (advance s) (token (advance s)).text ∧
      result = .yield (add name (token (advance s))) ∧ t = advance (advance s)
    else result = .done name ∧ t = s := by
  unfold ReaderOf at keys
  simp only [fieldStep, reads_bind]
  by_cases dot : (token s).text = "." <;>
    simp [dot, keys, and_assoc, exists_and_left] <;> simp [eq_comm, and_left_comm, and_comm, and_assoc]

private theorem steps_fields (keys : ReaderOf read allowed) (add : α → Token → α) (h : Steps (fun name => Reads (fieldStep read add name)) name s value t) :
    ∃ xs, Links allowed s xs t ∧ xs.foldl add name = value := by
  induction h with
  | done last =>
    have end_ := (step_eq keys add _).mp last
    split at end_
    · simp at end_
    · rename_i stop
      obtain ⟨same, rfl⟩ := end_
      exact ⟨[], .stop stop, (ForInStep.done.inj same).symm⟩
  | more first tail ih =>
    have begin := (step_eq keys add _).mp first
    split at begin
    · rename_i dot
      obtain ⟨field, same, rfl⟩ := begin
      cases ForInStep.yield.inj same
      obtain ⟨xs, rest, result⟩ := ih
      exact ⟨_, .cons dot field rest, result⟩
    · simp at begin

private theorem Links.steps (h : Links allowed s xs t) (keys : ReaderOf read allowed) (add : α → Token → α) (name : α) :
    Steps (fun first => Reads (fieldStep read add first)) name s (xs.foldl add name) t := by
  induction h generalizing name with
  | stop end_ => exact .done ((step_eq keys add _).mpr (by simp [end_]))
  | cons dot field _ ih =>
    exact .more ((step_eq keys add _).mpr (by simp [dot, field])) (ih _)

theorem fieldLoop_iff (keys : ReaderOf read allowed) (add : α → Token → α) : Reads (loop (fieldStep read add) root) s value t ↔
    ∃ xs, Links allowed s xs t ∧ xs.foldl add root = value := by
  rw [loop_iff]
  exact ⟨steps_fields keys add,fun ⟨_,h,eq⟩ => eq ▸ h.steps keys add root⟩

theorem dottedFields_iff (keys : ReaderOf read allowed) :
    Reads (dottedFields read name) s value t ↔ ∃ xs, Links allowed s xs t ∧ spelling name xs = value := by
  let add := fun (s : String) (t : Token) => s ++ "." ++ t.text
  have eq : dottedFields read name = loop (fieldStep read add) name := by
    unfold dottedFields fieldStep
    simp only [pure_bind,bind_pure]
    rfl
  rw [eq,fieldLoop_iff keys]
  rfl

theorem referenceFields_iff :
    Reads (referenceFields name) s value t ↔ ∃ xs, DeclaredFields s xs t ∧ spelling name xs = value :=
  dottedFields_iff (fun _ _ _ => reads_declaredName)

theorem selectorFields_iff :
    Reads (dottedFields identifier name) s value t ↔ ∃ xs, Fields s xs t ∧ spelling name xs = value :=
  dottedFields_iff (fun _ _ _ => reads_identifier)

def CatalogLabel (s : Cursor) :=
  let word := (token s).operandName.text
  if word.front == '`' then Grammar.Lexical.Name (Vive.Source.memberName word) true
  else Grammar.Lexical.Name word

theorem CatalogLabel.physical (h : CatalogLabel s) :
    Grammar.Lexical.Name (token s).operandName.unquoted.text true := by
  unfold CatalogLabel at h
  dsimp only at h
  unfold Token.unquoted
  split <;> rename_i quote
  · rw [if_pos quote] at h
    unfold Vive.Source.memberName at h
    split at h
    · exact h
    have bad := h.initial
    simp [beq_iff_eq.mp quote,Grammar.Lexical.Initial] at bad
  · rw [if_neg quote] at h
    unfold Grammar.Lexical.Name at h ⊢
    split at h <;> simp_all [Grammar.Lexical.Subsequent]
    intro c mem
    rcases h.2 c mem with letter | digit
    · exact .inl letter
    · exact .inr (.inl digit)

abbrev CatalogFields := Links (fun s _ => CatalogLabel s)

theorem memberName_iff : Reads (Parser.memberName kind) s n t ↔
    CatalogLabel s ∧ (token s).operandName.unquoted = n ∧ advance s = t := by
  by_cases quote : (token s).operandName.text.front = '`' <;>
    simp [Parser.memberName,Vive.Source.validMember,CatalogLabel,quote,Grammar.Lexical.name_iff,
      reads_ite,and_assoc]

/-- Recover the underlying token to use the common dotted-field theorem. -/
private def rawMember : Parse Token := do
  let t ← peek
  let _ ← Parser.memberName
  return t

private theorem raw : ReaderOf rawMember (fun s _ => CatalogLabel s) := by
  intro s n t
  simp [rawMember,memberName_iff,and_assoc,and_comm,and_left_comm]

private theorem decoded : Parser.memberName = (do return (← rawMember).operandName.unquoted) := by
  funext s
  simp only [rawMember,bind,EStateM.bind,peek_eq]
  cases read : Parser.memberName "a catalog" s with
  | error => rfl
  | ok x t => rw [←(memberName_iff.mp read).2.1]; rfl

def qualify (s : String) (t : Token) := s ++ "." ++ t.operandName.unquoted.text

theorem qualifiedFields : Reads (dottedFields Parser.memberName name) s value t ↔
    ∃ xs, CatalogFields s xs t ∧ xs.foldl qualify name = value := by
  have eq : dottedFields Parser.memberName name = Pass.Recursion.loop (fieldStep rawMember qualify) name := by
    rw [decoded]
    unfold dottedFields fieldStep qualify
    simp only [bind_assoc,pure_bind,bind_pure]
    rfl
  rw [eq, fieldLoop_iff raw]

def Path (s : Cursor) (key : Token) (t : Cursor) :=
  CatalogLabel s ∧ ∃ xs, CatalogFields (advance s) xs t ∧
    key = {(token s).operandName.unquoted with text := xs.foldl qualify (token s).operandName.unquoted.text}

theorem Path.site (h : Path s key t) : key.toSite = (token s).toSite := by
  obtain ⟨_,_,_,rfl⟩ := h
  have site : (token s).operandName.toSite = (token s).toSite := by
    cases e : (token s).privateSpelling? (token s).text <;>
      simp only [Token.operandName,e] <;> split <;> rfl
  unfold Token.unquoted
  split <;> exact site

theorem Path.boundary (h : Path s n t) : (token t).text ≠ "." := by
  obtain ⟨_, _, fields, _⟩ := h
  exact fields.boundary

theorem Path.span (h : Path s key t) : Span s t ∧ s.pos < t.pos := by
  obtain ⟨_, _, fields, _⟩ := h
  have moved := fields.span
  refine ⟨Span.advance.trans moved,?_⟩
  exact Nat.lt_of_succ_le moved.2

theorem reference_iff : Reads reference s n t ↔ Path s n t := by
  simp only [reference,reads_bind,memberName_iff,qualifiedFields,reads_pure]
  constructor
  · rintro ⟨_,_,⟨named,rfl,rfl⟩,_,_,⟨xs,fields,rfl⟩,rfl,rfl⟩
    exact ⟨named,xs,fields,rfl⟩
  · rintro ⟨named,xs,fields,rfl⟩
    exact ⟨_,_,⟨named,rfl,rfl⟩,_,_,⟨xs,fields,rfl⟩,rfl,rfl⟩

end ViveProofs.Parser
