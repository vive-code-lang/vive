-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Path
import ViveProofs.Parser.Suffix

/-! In a value expression, a dotted name followed by parentheses is
    a qualified callee. Otherwise its fields become successive field
    projections. The argument list carries its expressions in source order. -/

namespace ViveProofs.Parser
open Vive.Surface
open Vive.Surface.Parser (applicationName primary recordCall)
open Pass.Recursion (loop)
open scoped Pass.Recursion

inductive Argument (child : ExprRule) (args : Array Expr) (s : Cursor) :
    ForInStep (Array Expr) → Cursor → Prop
  | last (value : child 1 s e t) (end_ : (token t).text ≠ ",") :
      Argument child args s (.done (args.push e)) t
  | more (value : child 1 s e t) (comma : (token t).text = ",") :
      Argument child args s (.yield (args.push e)) (advance t)

/-- The input begins just after the opening parenthesis. -/
inductive Arguments (child : ExprRule) (s : Cursor) : Array Expr → Cursor → Prop
  | empty (close : (token s).text = ")") : Arguments child s #[] (advance s)
  | nonempty (first : (token s).text ≠ ")") (items : Steps (Argument child) #[] s args t)
      (close : (token t).text = ")") : Arguments child s args (advance t)

def recording (name : Token) (s : Cursor) :=
  {s with collectedCalls := s.collectedCalls.map (name.text :: ·)}

theorem recording_span (name : Token) (s : Cursor) : Span s (recording name s) := ⟨rfl, Nat.le_refl _⟩

inductive Reference (child : ExprRule) (s : Cursor) : Expr → Cursor → Prop
  | fields (root : Named s (token s).text) (links : Fields (advance s) xs t)
      (end_ : (token t).text ≠ "(") :
      Reference child s (xs.foldl Expr.field (.name (token s))) t
  | call (root : Named s (token s).text) (links : Fields (advance s) xs u)
      (open_ : (token u).text = "(")
      (values : Arguments child (recording (callName (token s) xs.toArray) (advance u)) args t) :
      Reference child s (.call (callName (token s) xs.toArray) args) t

theorem Lifts.argument {child other : ExprRule} (f : Lifts (child 1) (other 1) lo hi) (xs) :
    Lifts (Argument child xs) (Argument other xs) lo hi := by
  intro s y t h
  cases h with
  | last val close => exact (f val).map fun v => .last v close
  | more val comma => exact ((f val).after .advance).map fun v => .more v comma

theorem Lifts.arguments {child other : ExprRule} (f : Lifts (child 1) (other 1) lo hi) :
    Lifts (Arguments child) (Arguments other) lo hi := by
  intro s x t h
  cases h with
  | empty close => exact .known .advance (.empty close)
  | nonempty start args close =>
    exact ((steps f.argument args).after .advance).map fun xs => .nonempty start xs close

theorem Lifts.reference {child other : ExprRule} (f : Lifts (child 1) (other 1) (advance lo) hi) :
    Lifts (Reference child) (Reference other) lo hi := by
  intro s x t h
  cases h with
  | fields root names end_ => exact .known (Span.advance.trans names.span) (.fields root names end_)
  | call root names open_ args =>
    exact ((f.arguments args).before ((names.span.trans .advance).trans (recording_span _ _))).lead.map
      fun values => .call root names open_ values

private theorem ordinary (h : s.logicalFrame = false) : applicationName root s = .ok root s := by
  simp only [applicationName, bind, EStateM.bind, get, getThe, MonadStateOf.get, EStateM.get, peek_eq, h]
  rfl

private theorem recording_eq (s : Cursor) : recordCall name s = .ok () (recording name s) := by
  simp only [recordCall, bind, EStateM.bind, get, getThe, MonadStateOf.get, EStateM.get]
  cases hit : s.collectedCalls
  · simp only [recording, hit, Option.map_none]
    cases s
    cases hit
    rfl
  · simp only [recording, hit, Option.map_some]
    rfl

private def field (xs : Array Token) : Parse (ForInStep (Array Token)) := do
  if ← accept "." then return .yield (xs.push (← applicationName (← identifier)))
  return .done xs

private theorem field_iff (plain : s.logicalFrame = false) :
    Reads (field xs) s result t ↔
      if (token s).text = "." then
        Named (advance s) (token (advance s)).text ∧ result = .yield (xs.push (token (advance s))) ∧
          t = advance (advance s)
      else result = .done xs ∧ t = s := by
  have same (root) : applicationName root (advance (advance s)) = .ok root (advance (advance s)) :=
    ordinary plain
  unfold field
  rw [accept_bind]
  simp only [reads_bind, accept_bind, reads_identifier, reads_pure, pure_bind, ↓reduceIte,
    Bool.false_eq_true, and_assoc, exists_and_left, exists_eq_left']
  by_cases dot : (token s).text = "." <;>
    simp [dot, Reads, same, and_assoc, exists_and_left] <;> simp [and_assoc, and_comm, and_left_comm, eq_comm]

private theorem fields_sound (steps : Steps (fun xs => Reads (field xs)) first s xs t)
    (plain : s.logicalFrame = false) : ∃ rest, Fields s rest t ∧ xs.toList = first.toList ++ rest := by
  induction steps with
  | done stop =>
    have h := (field_iff plain).mp stop
    split at h
    · simp at h
    · rename_i end_
      obtain ⟨eq, rfl⟩ := h
      cases ForInStep.done.inj eq
      exact ⟨[], .stop end_, by simp⟩
  | more step _ ih =>
    have h := (field_iff plain).mp step
    split at h
    · rename_i dot
      obtain ⟨name, eq, rfl⟩ := h
      cases ForInStep.yield.inj eq
      obtain ⟨rest, tail, same⟩ := ih plain
      exact ⟨_, .cons dot name tail, by simpa [List.append_assoc] using same⟩
    · simp at h

private theorem Fields.complete (h : Fields s rest t) (first : Array Token) (plain : s.logicalFrame = false) :
    Steps (fun xs => Reads (field xs)) first s (first.toList ++ rest).toArray t := by
  induction h generalizing first with
  | stop e => simpa using Steps.done ((field_iff plain).mpr (by simp [e]))
  | @cons s _ _ dot name _ ih =>
    have next := ih (first.push (token (advance s))) plain
    simpa [List.append_assoc] using Steps.more ((field_iff plain).mpr (by simp [dot, name])) next

private theorem fields_iff (plain : s.logicalFrame = false) :
    Reads (loop field #[]) s xs t ↔ Fields s xs.toList t := by
  rw [loop_iff]
  constructor
  · intro h
    obtain ⟨_, tail, eq⟩ := fields_sound h plain
    rw [eq]
    exact tail
  · intro h
    simpa using h.complete #[] plain

private def arg (xs : Array Expr) : Parse (ForInStep (Array Expr)) := do
  let e ← expression
  if ← accept "," then return .yield (xs.push e)
  return .done (xs.push e)

private theorem arg_iff (xs s y t) : Reads (arg xs) s y t ↔ Argument ReadExpr xs s y t := by
  rw [arg, reads_bind]
  simp only [accept_bind, reads_pure, pure_bind, ↓reduceIte, Bool.false_eq_true]
  constructor
  · rintro ⟨_, _, value, ⟨comma,rfl,rfl⟩ | ⟨end_,rfl,rfl⟩⟩
    · exact .more value comma
    · exact .last value end_
  · intro h
    cases h with
    | more value comma => exact ⟨_, _, value, .inl ⟨comma, rfl, rfl⟩⟩
    | last value end_ => exact ⟨_, _, value, .inr ⟨end_, rfl, rfl⟩⟩

private def parseArguments : Parse (Array Expr) := do
  if ← accept ")" then return #[]
  let result ← loop arg #[]
  expect ")"
  return result

private theorem arguments_iff : Reads parseArguments s xs t ↔ Arguments ReadExpr s xs t := by
  rw [parseArguments, accept_bind]
  simp only [reads_bind, reads_expect, reads_pure, pure_bind, ↓reduceIte,
    Bool.false_eq_true, loop_iff, Steps.congr arg_iff]
  simp [and_assoc, exists_and_left]
  constructor
  · rintro (⟨close, rfl, rfl⟩ | ⟨start, _, _, items, close, rfl, rfl⟩)
    · exact .empty close
    · exact .nonempty start items close
  · intro h
    cases h with
    | empty close => exact .inl ⟨close, rfl, rfl⟩
    | nonempty start items close => exact .inr ⟨start, _, _, items, close, rfl, rfl⟩

private theorem ignore_peek (p : Parse α) : (peek >>= fun _ => p) = p := by
  funext s
  simp [bind, EStateM.bind, peek_eq]

private theorem ite_bind {cond : Prop} (p q : Parse α) (f : α → Parse β) [Decidable cond] :
    ((if cond then p else q) >>= f) = (if cond then p >>= f else q >>= f) := by
  split <;> rfl

def headWords := ["if", "!", "-", "match", "await", "spawn", "true", "false", "("]

private theorem implementation {word : String} (name : word ∉ headWords) (digit : tok.text.front.isDigit = false) :
    primary tok false word = (do
      let root ← applicationName (← identifier)
      let xs ← loop field #[]
      if ← accept "(" then
        let fn := callName root xs
        recordCall fn
        return .call fn (← parseArguments)
      return xs.foldl Expr.field (.name root)) := by
  rw [primary] <;> try solve | intro h; subst word; simp [headWords] at name
  unfold field parseArguments arg
  simp only [Token.isDecimal, digit, Bool.false_and, Bool.false_eq_true, ↓reduceIte, bind_assoc, ite_bind,
    pure_bind, forIn_eq, ignore_peek]

private theorem reads_record {u : Unit} : Reads (recordCall name) s u t ↔ recording name s = t := by
  cases u
  simp [Reads, recording_eq]

theorem primary_reference_iff {word : String} (value : s.logicalFrame = false) (ordinaryName : word ∉ headWords)
    (digit : (token s).text.front.isDigit = false) :
    Reads (primary (token s) false word) s e t ↔ Reference ReadExpr s e t := by
  have app (u v t) : Reads (applicationName u) (advance s) v t ↔ u = v ∧ advance s = t := by
    simp [Reads, ordinary (s := advance s) value]
  have fields (names t) := fields_iff (xs := names) (t := t) (s := advance s) value
  rw [implementation ordinaryName digit]
  simp only [reads_bind, reads_identifier, reads_pure, reads_record, reads_ite, pure_bind,
    and_assoc, exists_and_left, exists_eq_left', app, fields, arguments_iff]
  simp [and_assoc, exists_and_left]

  constructor
  · rintro ⟨root, xs, u, links, ⟨stop, rfl, rfl⟩ | ⟨start, args, values, rfl⟩⟩
    · simpa using Reference.fields (child := ReadExpr) root links stop
    · have h : Arguments ReadExpr (recording (callName (token s) xs.toList.toArray) (advance u)) args t := by
        simpa using values
      simpa using Reference.call root links start h
  · intro h
    cases h with
    | @fields names out root links stop =>
      exact ⟨root, names.toArray, _, by simpa using links, .inl ⟨stop, by simp, rfl⟩⟩
    | @call names u args t root links start values =>
      exact ⟨root, names.toArray, _, by simpa using links, .inr ⟨start, _, values, rfl⟩⟩

end ViveProofs.Parser
