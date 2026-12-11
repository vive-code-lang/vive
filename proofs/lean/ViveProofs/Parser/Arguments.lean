-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Path
import ViveProofs.Parser.Arguments.Fill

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

/-- Reading a qualified spelling preserves resolution from its first token. -/
theorem Span.fieldExpr (h : Span s t) (n : Token) (xs : Array Token) (after : Nat) :
    t.fieldExpr n xs after = s.fieldExpr n xs after := congrArg (·.fieldExpr n xs after) h.same

private theorem ordinary_fields {s : Cursor} (h : s.logicalFrame = false) (n : Token) (xs : Array Token) :
    s.fieldExpr n xs after = xs.foldl Expr.field (s.placeExpr n) := by
  simp [Cursor.fieldExpr, Cursor.endpoint?, h, Id.run]

theorem place_shadows_endpoint {s : Cursor} (n : Token) (xs : Array Token)
    (place : s.hasPlace n.text = true) :
    s.fieldExpr n xs after = xs.foldl Expr.field (s.placeExpr n) := by
  simp [Cursor.fieldExpr, Cursor.endpoint?, place, Id.run]

/-- Resolved endpoints expand at the use site. Integer endpoints synthesize
    a signed literal, and floating endpoints preserve their width and bits. -/
theorem endpoint_literal {s : Cursor} (n key : Token) (v : ScalarEndpoint)
    (logical : s.logicalFrame = true) (free : s.hasPlace n.text = false)
    (member : NumericMember.named? key.text = some property)
    (endpoint : s.scalarEndpoint? n.text property = some v)
    (direct : key.text ≠ "bits") :
    s.fieldExpr n #[key] after = v.expr n := by
  simp [Cursor.fieldExpr, Cursor.endpoint?, callName, Id.run, *]

/-- The subscript selects from the resolved word. Without a subscript
    the same raw endpoint remains a literal in the enclosing expression. -/
theorem endpoint_bits {s : Cursor} (n key : Token) (path : Array Token) (v : Int)
    (tag : key.text = "bits")
    (known : s.endpoint? n.text "bits" (fun () => (callName n path).text) = some (.integer v)) :
    s.fieldExpr n (path.push key) after =
      if s.tokens[after]?.any (·.text == "[") then .field ((ScalarEndpoint.integer v).expr n) key
      else (ScalarEndpoint.integer v).expr n := by
  simp [Cursor.fieldExpr, tag, known, Id.run]

/-- A bare label has its authored spelling even in a scope that binds a
    field at the same name. The expression still denotes the live field. -/
theorem place_bare (s : Cursor) (t : Token) :
    (s.placeExpr t).bareName? = some (t.toSite.token t.tagName) := by
  unfold Cursor.placeExpr
  split
  · rfl
  · rename_i path h
    let alias := fun text => { t with text, role := .spelling t.tagName }
    have keep (xs : List String) (e : Expr)
        (old : e.bareName? = some (t.toSite.token t.tagName)) :
        (xs.foldl (fun x field => Expr.field x (alias field)) e).bareName? =
          some (t.toSite.token t.tagName) := by
      induction xs generalizing e with
      | nil => exact old
      | cons head tail ih => exact ih _ rfl
    let select := fun (e : Expr) (item : PlaceIndex × List String) =>
      let idx := match item.1 with
        | .saved n => Expr.name (alias ("#" ++ n))
        | .literal v => Expr.literal (alias (toString v)) v
      item.2.foldl (fun x field => Expr.field x (alias field)) (Expr.index e t.toSite idx)
    have items (xs : List (PlaceIndex × List String)) (e : Expr)
        (old : e.bareName? = some (t.toSite.token t.tagName)) :
        (xs.foldl select e).bareName? = some (t.toSite.token t.tagName) := by
      induction xs generalizing e with
      | nil => exact old
      | cons head tail ih =>
        apply ih
        rcases head with ⟨idx,fs⟩
        cases idx <;> apply keep <;> simp [Expr.bareName?,alias,Token.toSite,Token.constructorName]
    exact items path.items _ (keep path.fields _ rfl)

inductive Reference (child : ExprRule) (s : Cursor) : Expr → Cursor → Prop
  | fields (root : Named s (token s).text) (links : Fields (advance s) xs t)
      (end_ : (token t).text ≠ "(") :
      Reference child s (xs.foldl Expr.field (s.placeExpr (token s))) t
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

theorem Lifts.callActual {child other : ExprRule} (f : Lifts (child 1) (other 1) lo hi) (mode) :
    Lifts (CallActual mode child 1) (CallActual mode other 1) lo hi := by
  intro s x t h
  unfold CallActual at h ⊢
  split <;> rename_i selected <;> simp only [selected,Bool.false_eq_true,↓reduceIte] at h
  · obtain ⟨key,_,value,rfl⟩ := h
    exact ((f value).before (Span.advance.trans .advance)).map fun arg => ⟨key,_,arg,rfl⟩
  split <;> rename_i selected <;> simp only [selected,Bool.false_eq_true,↓reduceIte] at h
  · exact .known h.span h
  · exact f h

private def arg (logical : Bool) (xs : Array Expr) : Parse (ForInStep (Array Expr)) := do
  let e ← Parser.argument logical
  if ← accept "," then return .yield (xs.push e)
  return .done (xs.push e)

private theorem arg_iff (mode xs s y t) : Reads (arg mode xs) s y t ↔ Argument (CallActual mode ReadExpr) xs s y t := by
  rw [arg, reads_bind]
  simp only [argument_iff, accept_bind, reads_pure, pure_bind, ↓reduceIte, Bool.false_eq_true]
  constructor
  · rintro ⟨_, _, value, ⟨comma,rfl,rfl⟩ | ⟨end_,rfl,rfl⟩⟩
    · exact .more value comma
    · exact .last value end_
  · intro h
    cases h with
    | more value comma => exact ⟨_, _, value, .inl ⟨comma, rfl, rfl⟩⟩
    | last value end_ => exact ⟨_, _, value, .inr ⟨end_, rfl, rfl⟩⟩

private def parseArguments (logical : Bool) : Parse (Array Expr) := do
  if ← accept ")" then return #[]
  let result ← loop (arg logical) #[]
  expect ")"
  return result

private theorem arguments_iff : Reads (parseArguments mode) s xs t ↔ Arguments (CallActual mode ReadExpr) s xs t := by
  rw [parseArguments, accept_bind]
  simp only [reads_bind, reads_expect, reads_pure, pure_bind, ↓reduceIte,
    Bool.false_eq_true, loop_iff, Steps.congr (arg_iff mode)]
  simp [and_assoc, exists_and_left]
  constructor
  · rintro (⟨close, rfl, rfl⟩ | ⟨start, _, _, items, close, rfl, rfl⟩)
    · exact .empty close
    · exact .nonempty start items close
  · intro h
    cases h with
    | empty close => exact .inl ⟨close, rfl, rfl⟩
    | nonempty start items close => exact .inr ⟨start, _, _, items, close, rfl, rfl⟩

private theorem ite_bind {cond : Prop} (p q : Parse α) (f : α → Parse β) [Decidable cond] :
    ((if cond then p else q) >>= f) = (if cond then p >>= f else q >>= f) := by
  split <;> rfl

def headWords := ["[", ".", "..", "if", "!", "-", "~", "match", "await", "spawn", "true", "false", "("]

private theorem implementation {word : String} (name : word ∉ headWords) (digit : tok.text.front.isDigit = false)
    (plain : (mode && tok.text.startsWith "\"") = false) :
    primary tok mode word = (do
      let root ← applicationName (← identifier)
      let xs ← loop field #[]
      if ← accept "(" then
        let fn := callName root xs
        recordCall fn
        return .call fn (← parseArguments mode)
      return (← get).fieldExpr root xs) := by
  rw [primary] <;> try solve | intro h; subst word; simp [headWords] at name
  unfold field parseArguments arg Vive.Surface.Parser.arguments
  simp only [Token.isDecimal,Token.isBase10, digit, plain, Bool.false_and, Bool.false_eq_true, ↓reduceIte, bind_assoc, ite_bind,
    pure_bind, forIn_eq]

private theorem reads_record {u : Unit} : Reads (recordCall name) s u t ↔ recording name s = t := by
  cases u
  simp [Reads, recording_eq]

theorem primary_reference_iff {word : String} (value : s.logicalFrame = false) (ordinaryName : word ∉ headWords)
    (digit : (token s).text.front.isDigit = false) :
    Reads (primary (token s) false word) s e t ↔ Reference ReadExpr s e t := by
  have app (u v t) : Reads (applicationName u) (advance s) v t ↔ u = v ∧ advance s = t := by
    simp [Reads, ordinary (s := advance s) value]
  have fields (names t) := fields_iff (xs := names) (t := t) (s := advance s) value
  rw [implementation ordinaryName digit (by rfl)]
  simp only [reads_bind, reads_identifier, reads_pure, reads_get, reads_record, reads_ite, pure_bind,
    and_assoc, exists_and_left, exists_eq_left', app, fields, arguments_iff]
  simp [and_assoc, exists_and_left]

  constructor
  · rintro ⟨root, xs, u, links, ⟨stop, rfl, rfl⟩ | ⟨start, args, values, rfl⟩⟩
    · rw [(Span.advance.trans links.span).fieldExpr, ordinary_fields value]
      simpa using Reference.fields (child := ReadExpr) root links stop
    · have h : Arguments ReadExpr (recording (callName (token s) xs.toList.toArray) (advance u)) args t := by
        simpa using values
      simpa using Reference.call root links start h
  · intro h
    cases h with
    | @fields names out root links stop =>
      exact ⟨root, names.toArray, _, by simpa using links,
        .inl ⟨stop, by simp [(Span.advance.trans links.span).fieldExpr, ordinary_fields value], rfl⟩⟩
    | @call names u args t root links start values =>
      exact ⟨root, names.toArray, _, by simpa using links, .inr ⟨start, _, values, rfl⟩⟩


namespace Applications

def Contextual (child : ExprRule) (s : Cursor) (e : Expr) (t : Cursor) :=
  (token (advance s)).text = "(" ∧ ∃ args,
    Arguments (CallActual true child) (advance (advance s)) args t ∧ e = .call (token s) args

theorem contextual_lifts {child other : ExprRule} (f : Lifts (child 1) (other 1) (advance lo) hi) :
    Lifts (Contextual child) (Contextual other) lo hi := by
  rintro s e t ⟨start,args,vals,eq⟩
  have pass : Lifts (CallActual true child 1) (CallActual true other 1) (advance lo) hi := f.callActual true
  exact ((pass.arguments vals).before .advance).lead.map fun xs => ⟨start,args,xs,eq⟩

theorem contextual_iff : Reads (primary (token s) true ".") s e t ↔ Contextual ReadExpr s e t := by
  have impl : primary (token s) true "." = (do
      discard take
      expect "("
      return .call (token s) (← parseArguments true)) := by
    rw [primary]
    unfold parseArguments arg Vive.Surface.Parser.arguments
    simp only [Bool.false_eq_true,↓reduceIte,bind_assoc,ite_bind,pure_bind,forIn_eq]
  rw [impl]
  simp [Contextual,reads_bind,reads_discard,arguments_iff,and_assoc,exists_and_left,eq_comm]

/-- A name component may attach a balanced type argument slice. -/
def Component (s : Cursor) (n : Token) (t : Cursor) :=
  Named s (token s).text ∧ Applied (token s) (advance s) n t

inductive Member (xs : Array Token) (s : Cursor) : ForInStep (Array Token) → Cursor → Prop
  | done (stop : (token s).text ≠ ".") : Member xs s (.done xs) s
  | more (dot : (token s).text = ".") (read : Component (advance s) n t) : Member xs s (.yield (xs.push n)) t

inductive Qualified (mode : Bool) (child : ExprRule) (s : Cursor) : Expr → Cursor → Prop
  | fields (root : Component s n u) (rest : Steps Member #[] u xs t) (end_ : (token t).text ≠ "(") :
      Qualified mode child s (s.fieldExpr n xs t.pos) t
  | call (root : Component s n u) (rest : Steps Member #[] u xs v) (open_ : (token v).text = "(")
      (args : Arguments (CallActual mode child) (recording (callName n xs) (advance v)) vals t) :
      Qualified mode child s (.call (callName n xs) vals) t

theorem members_span (h : Steps Member xs s ys t) : Span s t := by
  induction h with
  | done stop => cases stop; exact .refl
  | more first _ ih =>
    cases first with
    | more _ n => exact ((Span.advance.trans .advance).trans n.2.span).trans ih

theorem substitute {child other : ExprRule} (f : Lifts (child 1) (other 1) (advance lo) hi) :
    Lifts (Qualified mode child) (Qualified mode other) lo hi := by
  intro s x t h
  cases h with
  | fields root rest stop =>
    exact .known ((Span.advance.trans root.2.span).trans (members_span rest)) (.fields root rest stop)
  | call root rest start vals =>
    have before := (root.2.span.trans (members_span rest)).trans .advance
    have pass : Lifts (CallActual mode child 1) (CallActual mode other 1) (advance lo) hi := f.callActual mode
    exact ((pass.arguments vals).before (before.trans (recording_span _ _))).lead.map
      fun args => .call root rest start args

private theorem member_iff (xs s y t) : Reads (field xs) s y t ↔ Member xs s y t := by
  unfold field
  rw [accept_bind]
  simp only [reads_bind,reads_identifier,application_iff,reads_pure,pure_bind,↓reduceIte,
    Bool.false_eq_true,and_assoc,exists_and_left,exists_eq_left']
  simp [and_assoc,exists_and_left]
  constructor
  · rintro (⟨dot,id,_,app,rfl⟩ | ⟨end_,rfl,rfl⟩)
    · exact .more dot ⟨id,app⟩
    · exact .done end_
  · intro h
    cases h with
    | done end_ => exact .inr ⟨end_,rfl,rfl⟩
    | more dot part => exact .inl ⟨dot,part.1,_,part.2,rfl⟩

theorem qualified_iff {word : String} (ordinaryName : word ∉ headWords)
    (digit : (token s).text.front.isDigit = false) (plain : (mode && (token s).text.startsWith "\"") = false) :
    Reads (primary (token s) mode word) s e t ↔ Qualified mode ReadExpr s e t := by
  rw [implementation ordinaryName digit plain]
  simp only [reads_bind,reads_identifier,application_iff,loop_iff,Steps.congr member_iff,reads_record,arguments_iff,
    reads_ite,reads_get,reads_pure,pure_bind,and_assoc,exists_and_left,exists_eq_left']
  simp [and_assoc,exists_and_left]
  constructor
  · rintro ⟨id,_,_,app,_,_,rest,⟨stop,rfl,rfl⟩ | ⟨start,_,vals,rfl⟩⟩
    · rw [((Span.advance.trans app.span).trans (members_span rest)).fieldExpr]
      exact .fields ⟨id,app⟩ rest stop
    · exact .call ⟨id,app⟩ rest start vals
  · intro h
    cases h with
    | fields root rest stop =>
      have same := (Span.advance.trans root.2.span).trans (members_span rest)
      exact ⟨root.1,_,_,root.2,_,_,rest,.inl ⟨stop,by rw [same.fieldExpr],rfl⟩⟩
    | call root rest start vals => exact ⟨root.1,_,_,root.2,_,_,rest,.inr ⟨start,_,vals,rfl⟩⟩

/-- The selected field can acquire type arguments and a call frame when
    its receiver contains a subscript. The arguments follow that receiver. -/
inductive Selection (mode : Bool) (child : ExprRule) (base : Expr) (field : Token) (s : Cursor) : Expr → Cursor → Prop
  | plain (disabled : base.methodCandidate mode (token s) = false) :
      Selection mode child base field s (.field base field) s
  | field (enabled : base.methodCandidate mode (token s) = true) (name : Applied field s n t) (end_ : (token t).text ≠ "(") :
      Selection mode child base field s (.field base field) t
  | method (enabled : base.methodCandidate mode (token s) = true) (name : Applied field s n u) (open_ : (token u).text = "(")
      (args : Arguments (CallActual mode child) (recording n.methodSuffix (advance u)) vals t) :
      Selection mode child base field s (.call n.methodSuffix (#[base] ++ vals)) t

theorem selection_lifts {child other : ExprRule} (f : Lifts (child 1) (other 1) lo hi) :
    Lifts (Selection mode child base key) (Selection mode other base key) lo hi := by
  intro s x t h
  cases h with
  | plain off => exact .known .refl (.plain off)
  | field on name stop => exact .known name.span (.field on name stop)
  | method on name open_ vals =>
    have pass : Lifts (CallActual mode child 1) (CallActual mode other 1) lo hi := f.callActual mode
    exact ((pass.arguments vals).before ((name.span.trans .advance).trans (recording_span _ _))).map
      fun args => .method on name open_ args

private theorem frame_args_eq (mode : Bool) : Parser.arguments (Parser.argument mode) = parseArguments mode := by
  unfold Parser.arguments parseArguments arg
  simp only [forIn_eq,bind_assoc,pure_bind]

theorem selection_iff :
    Reads (Parser.selectMember base key mode (Parser.argument mode)) s e t ↔ Selection mode ReadExpr base key s e t := by
  unfold Parser.selectMember
  rw [frame_args_eq]
  simp only [reads_bind,reads_peek,and_assoc,exists_and_left,exists_eq_left']
  cases active : base.methodCandidate mode (token s)
  · simp only [Bool.false_eq_true,↓reduceIte,reads_pure]
    constructor
    · rintro ⟨rfl,rfl⟩
      exact .plain active
    · intro h
      cases h with
      | plain => exact ⟨rfl,rfl⟩
      | field on | method on => simp [active] at on
  · simp only [↓reduceIte,reads_bind,application_iff,accept_bind,reads_record,arguments_iff,reads_pure,
      pure_bind,Bool.false_eq_true,and_assoc,exists_and_left,exists_eq_left']
    simp [and_assoc,exists_and_left,reads_record,arguments_iff]
    constructor
    · rintro ⟨_,_,name,⟨stop,rfl,rfl⟩ | ⟨start,_,args,rfl⟩⟩
      · exact .field active name stop
      · exact .method active name start args
    · intro h
      cases h with
      | plain off => simp [active] at off
      | field _ name end_ => exact ⟨_,_,name,.inl ⟨end_,rfl,rfl⟩⟩
      | method _ name open_ vals => exact ⟨_,_,name,.inr ⟨open_,_,vals,rfl⟩⟩

end Applications


end ViveProofs.Parser
