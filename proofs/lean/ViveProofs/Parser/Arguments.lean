-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Lists
import ViveProofs.Parser.Path
import ViveProofs.Parser.Arguments.Fill

/-! A leading dot introduces a contextual constructor. A dotted name with a root and parentheses is
    a qualified callee. Otherwise its fields become successive field
    projections. The argument list carries its expressions in source order. -/

namespace ViveProofs.Parser
open Vive.Surface
open Vive.Surface.Parser (applicationName primary)
open Pass.Recursion (loop)
open scoped Pass.Recursion

/-- The input begins just after the opening parenthesis. -/
inductive Arguments (child : ExprRule) (s : Cursor) : Array Expr → Cursor → Prop
  | empty (close : (token s).text = ")") : Arguments child s #[] (advance s)
  | nonempty (first : (token s).text ≠ ")") (items : Separated (child 1) s args.toList t)
      (close : (token t).text = ")") : Arguments child s args (advance t)

/-- Reading a qualified spelling preserves resolution from its first token. -/
theorem Span.fieldExpr (h : Span s t) (n : Token) (xs : Array Token) :
    t.fieldExpr n xs = s.fieldExpr n xs :=
  congrArg (·.fieldExpr n xs) h.same

/-- Unrelated caller places and opened fields cannot affect the read
    of a name hidden at this lexical site. -/
theorem hidden_field (c : Cursor) (n : Token) (xs : Array Token) (hidden : c.placeVisible n = false)
    (places : Std.HashSet String) (aliases : NamedPlaces) :
    ({c with placeNames := places, fieldNames := aliases} : Cursor).fieldExpr n xs = c.fieldExpr n xs := by
  have plain (s : Cursor) (invisible : s.placeVisible n = false) : s.placeExpr n = .name n := by
    cases hit : s.fieldNames[n.text]? <;> simp [Cursor.placeExpr,Option.filter,hit,invisible]
  let t := {c with placeNames := places, fieldNames := aliases}
  have clear := plain t hidden
  change t.fieldExpr n xs = c.fieldExpr n xs
  simp [Cursor.fieldExpr,Cursor.endpoint?,Cursor.hasPlaceAt,clear,plain c hidden,t,hidden]

theorem place_shadows_endpoint {s : Cursor} (n : Token) (xs : Array Token)
    (place : s.hasPlaceAt n = true) :
    s.fieldExpr n xs = xs.foldl (selectedField s.values?) (s.placeExpr n) := by
  simp [Cursor.fieldExpr, Cursor.endpoint?, place]
  rfl

/-- Resolved endpoints keep their declared type at the use site. -/
theorem endpoint_literal {s : Cursor} (n key : Token) (v : ScalarEndpoint)
    (free : s.hasPlaceAt n = false)
    (member : NumericMember.named? key.text = some property)
    (endpoint : s.scalarEndpoint? (some n) n.text property = some v)
    (direct : key.text ≠ "bits") :
    s.fieldExpr n #[key] = v.expr n := by
  simp [Cursor.fieldExpr, Cursor.endpoint?, callName, Id.run, *]

/-- A raw endpoint keeps its explicit word selection, with or without
    a following subscript. -/
theorem endpoint_bits {s : Cursor} (n key : Token) (path : Array Token) (v : ScalarEndpoint)
    (tag : key.text = "bits")
    (known : s.endpoint? n "bits" (fun () => (callName n path).text) = some v) :
    s.fieldExpr n (path.push key) = .field (v.expr n) key := by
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
    let project := fun x field => selectedField s.values? x (t.fieldAlias field)
    have keep (xs : List Token) (e : Expr)
        (old : e.bareName? = some (t.toSite.token t.tagName)) :
        (xs.foldl project e).bareName? =
          some (t.toSite.token t.tagName) := by
      induction xs generalizing e with
      | nil => exact old
      | cons head tail ih => exact ih _ rfl
    let select := fun (e : Expr) (item : PlaceIndex × List Token) =>
      let idx := item.1.expression alias
      item.2.foldl project (Expr.index e t.toSite idx)
    have items (xs : List (PlaceIndex × List Token)) (e : Expr)
        (old : e.bareName? = some (t.toSite.token t.tagName)) :
        (xs.foldl select e).bareName? = some (t.toSite.token t.tagName) := by
      induction xs generalizing e with
      | nil => exact old
      | cons head tail ih =>
        apply ih
        rcases head with ⟨idx,fs⟩
        cases idx <;> rename_i _ byte <;> cases byte <;> apply keep <;>
          simp [PlaceIndex.expression,Expr.bareName?,alias,Token.toSite,Token.constructorName]
    exact items path.items _ (keep path.fields _ rfl)

theorem Lifts.arguments {child other : ExprRule} (f : Lifts (child 1) (other 1) lo hi) :
    Lifts (Arguments child) (Arguments other) lo hi := by
  intro s x t h
  cases h with
  | empty close => exact .known .advance (.empty close)
  | nonempty start args close =>
    exact ((f.separated args).after .advance).map fun xs => .nonempty start xs close

private def field (xs : Array Token) : Parse (ForInStep (Array Token)) := do
  if ← accept "." then return .yield (xs.push (← applicationName (← identifier)))
  return .done xs

theorem Lifts.callActual {child other : ExprRule} (f : Lifts (child 1) (other 1) lo hi) :
    Lifts (CallActual child 1) (CallActual other 1) lo hi := by
  intro s x t h
  unfold CallActual at h ⊢
  split <;> rename_i selected <;> simp only [selected,Bool.false_eq_true,↓reduceIte] at h
  · obtain ⟨_,_,label,_,value,rfl⟩ := h
    exact ((f value).before label.span).map fun arg => ⟨_,_,label,_,arg,rfl⟩
  split <;> rename_i selected <;> simp only [selected,Bool.false_eq_true,↓reduceIte] at h
  · exact .known h.2.span h
  · exact f h

private theorem list_iff : Reads (Parser.commaList Parser.argument) s xs t ↔
    Separated (CallActual ReadExpr 1) s xs.toList t := by
  rw [commaList_iff]
  exact ⟨fun h => h.map (fun _ _ _ => argument_iff.mp), fun h => h.map (fun _ _ _ => argument_iff.mpr)⟩

private theorem arguments_iff : Reads (Parser.arguments Parser.argument) s xs t ↔
    Arguments (CallActual ReadExpr) s xs t := by
  simp [Parser.arguments, list_iff, and_assoc, exists_and_left]
  constructor
  · rintro (⟨start,_,_,items,close,rfl,rfl⟩ | ⟨close,rfl,rfl⟩)
    · exact .nonempty start items close
    · exact .empty close
  · intro h
    cases h with
    | empty close => exact .inr ⟨close,rfl,rfl⟩
    | nonempty start items close => exact .inl ⟨start,_,_,items,close,rfl,rfl⟩

private theorem ite_bind {cond : Prop} (p q : Parse α) (f : α → Parse β) [Decidable cond] :
    ((if cond then p else q) >>= f) = (if cond then p >>= f else q >>= f) := by
  split <;> rfl

def headWords := ["[", ".", "..", "if", "!", "-", "~", "match", "await", "spawn", "true", "false", "("]

private theorem implementation {word : String} (name : word ∉ headWords) (digit : tok.text.front.isDigit = false)
    (negative : tok.negativeCell = false)
    (plain : Vive.Core.ByteLiterals.quoted tok.text = false) :
    primary tok word = (do
      let root ← applicationName (← identifier)
      let xs ← loop field #[]
      if ← acceptKeyword "(" then
        let c ← get
        let name := c.expressionTarget tok root xs
        return c.applyTarget name root xs (← Parser.arguments Parser.argument)
      return (← get).fieldExpr root xs) := by
  rw [primary] <;> try solve | intro h; subst word; simp [headWords] at name
  unfold field
  simp only [negative,Token.isDecimal,Token.isBase10, digit, plain, Bool.false_and, Bool.false_eq_true, ↓reduceIte, bind_assoc, ite_bind,
    pure_bind, forIn_eq]

namespace Applications

def Contextual (child : ExprRule) (s : Cursor) (e : Expr) (t : Cursor) :=
  let a := advance s
  (((token a).text = "(" ∧ (token a).lexical) ∧ ∃ args, Arguments (CallActual child) (advance a) args t ∧
    e = .call (token s) args) ∨
  ((token a).text ≠ "(" ∧ Named a (token a).text ∧ ((token (advance a)).text = "(" ∧ (token (advance a)).lexical) ∧
    ∃ args, Arguments (CallActual child) (advance (advance a)) args t ∧
      e = .call {token s with text := "." ++ (token a).operandName.unquoted.text, role := .constructor} args)

theorem contextual_lifts {child other : ExprRule} (f : Lifts (child 1) (other 1) (advance lo) hi) :
    Lifts (Contextual child) (Contextual other) lo hi := by
  have pass : Lifts (CallActual child 1) (CallActual other 1) (advance lo) hi := f.callActual
  rintro s e t (⟨start,args,vals,eq⟩ | ⟨hne,name,start,args,vals,eq⟩)
  · exact ((pass.arguments vals).before .advance).lead.map fun xs => Or.inl ⟨start,args,xs,eq⟩
  · exact (((pass.arguments vals).before .advance).before .advance).lead.map fun xs =>
      Or.inr ⟨hne,name,start,args,xs,eq⟩

theorem contextual_iff : Reads (primary (token s) ".") s e t ↔ Contextual ReadExpr s e t := by
  have impl : primary (token s) "." = (do
      discard take
      let head ← if (← peek).text == "(" then pure (token s) else do
        let tag ← identifier
        pure {token s with text := "." ++ tag.operandName.unquoted.text, role := .constructor}
      expectKeyword "("
      return .call head (← Parser.arguments Parser.argument)) := by
    rw [primary]
  rw [impl]
  simp only [reads_bind,reads_discard,reads_take,reads_peek,and_assoc,exists_and_left,exists_eq_left']
  by_cases h : (token (advance s)).text = "(" <;>
    simp [Contextual,h,reads_bind,arguments_iff,and_assoc,exists_and_left,eq_comm (b := e)]

/-- A name component may attach a balanced type argument slice. -/
def Component (s : Cursor) (n : Token) (t : Cursor) :=
  Named s (token s).text ∧ Applied (token s) (advance s) n t

inductive Member (xs : Array Token) (s : Cursor) : ForInStep (Array Token) → Cursor → Prop
  | done (stop : (token s).text ≠ ".") : Member xs s (.done xs) s
  | more (dot : (token s).text = ".") (read : Component (advance s) n t) : Member xs s (.yield (xs.push n)) t

abbrev target (s v : Cursor) (n : Token) (xs : Array Token) :=
  (advance v).expressionTarget (token s) n xs

inductive Qualified (child : ExprRule) (s : Cursor) : Expr → Cursor → Prop
  | fields (root : Component s n u) (rest : Steps Member #[] u xs t) (end_ : (token t).text ≠ "(") :
      Qualified child s (s.fieldExpr n xs) t
  | call (root : Component s n u) (rest : Steps Member #[] u xs v) (open_ : (token v).text = "(" ∧ (token v).lexical)
      (args : Arguments (CallActual child) (advance v) vals t) :
      Qualified child s ((advance v).applyTarget (target s v n xs) n xs vals) t

theorem members_span (h : Steps Member xs s ys t) : Span s t := by
  induction h with
  | done stop => cases stop; exact .refl
  | more first _ ih =>
    cases first with
    | more _ n => exact ((Span.advance.trans .advance).trans n.2.span).trans ih

theorem substitute {child other : ExprRule} (f : Lifts (child 1) (other 1) (advance lo) hi) :
    Lifts (Qualified child) (Qualified other) lo hi := by
  intro s x t h
  cases h with
  | fields root rest stop =>
    exact .known ((Span.advance.trans root.2.span).trans (members_span rest)) (.fields root rest stop)
  | call root rest start vals =>
    have before := (root.2.span.trans (members_span rest)).trans .advance
    have pass : Lifts (CallActual child 1) (CallActual other 1) (advance lo) hi := f.callActual
    exact ((pass.arguments vals).before before).lead.map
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
    (digit : (token s).text.front.isDigit = false) (negative : (token s).negativeCell = false)
    (plain : Vive.Core.ByteLiterals.quoted (token s).text = false) :
    Reads (primary (token s) word) s e t ↔ Qualified ReadExpr s e t := by
  rw [implementation ordinaryName digit negative plain]
  simp only [reads_bind,reads_identifier,application_iff,loop_iff,Steps.congr member_iff,arguments_iff,
    reads_ite,reads_get,reads_pure,pure_bind,and_assoc,exists_and_left,exists_eq_left']
  simp [and_assoc,exists_and_left]
  constructor
  · rintro ⟨id,_,_,app,_,_,rest,⟨stop,rfl,rfl⟩ | ⟨start,lexical,_,vals,rfl⟩⟩
    · rw [((Span.advance.trans app.span).trans (members_span rest)).fieldExpr]
      exact .fields ⟨id,app⟩ rest stop
    · exact .call ⟨id,app⟩ rest ⟨start,lexical⟩ vals
  · intro h
    cases h with
    | fields root rest stop =>
      have same := (Span.advance.trans root.2.span).trans (members_span rest)
      refine ⟨root.1,_,_,root.2,_,_,rest,.inl ⟨stop,?_⟩⟩
      rw [same.fieldExpr]
      exact ⟨rfl,rfl⟩
    | call root rest start vals => exact ⟨root.1,_,_,root.2,_,_,rest,.inr ⟨start.1,start.2,_,vals,rfl⟩⟩

/-- The selected field can acquire type arguments and a call frame when
    its receiver contains a subscript. The arguments follow that receiver. -/
inductive Selection (child : ExprRule) (base : Expr) (field : Token) (s : Cursor) : Expr → Cursor → Prop
  | plain (disabled : base.methodCandidate (token s) = false) :
      Selection child base field s (selectedField s.values? base field.unquoted) s
  | field (enabled : base.methodCandidate (token s) = true) (name : Applied field s n t) (end_ : (token t).text ≠ "(") :
      Selection child base field s (selectedField s.values? base n) t
  | method (enabled : base.methodCandidate (token s) = true) (name : Applied field s n u) (open_ : (token u).text = "(" ∧ (token u).lexical)
      (args : Arguments (CallActual child) (advance u) vals t) :
      Selection child base field s (.call n.methodSuffix (#[base] ++ vals)) t

theorem selection_lifts {child other : ExprRule} (f : Lifts (child 1) (other 1) lo hi) :
    Lifts (Selection child base key) (Selection other base key) lo hi := by
  intro s x t h
  cases h with
  | plain off => exact .known .refl (.plain off)
  | field on name stop => exact .known name.span (.field on name stop)
  | method on name open_ vals =>
    have pass : Lifts (CallActual child 1) (CallActual other 1) lo hi := f.callActual
    exact ((pass.arguments vals).before (name.span.trans .advance)).map
      fun args => .method on name open_ args

theorem selection_iff :
    Reads (Parser.selectMember base key Parser.argument) s e t ↔ Selection ReadExpr base key s e t := by
  unfold Parser.selectMember
  simp only [reads_bind,reads_get,reads_peek,and_assoc,exists_and_left,exists_eq_left']
  cases active : base.methodCandidate (token s)
  · simp only [Bool.false_eq_true,↓reduceIte,reads_pure]
    constructor
    · rintro ⟨rfl,rfl⟩
      exact .plain active
    · intro h
      cases h with
      | plain => exact ⟨rfl,rfl⟩
      | field on | method on => simp [active] at on
  · simp only [↓reduceIte,reads_bind,application_iff,accept_bind,arguments_iff,reads_pure,
      pure_bind,Bool.false_eq_true,and_assoc,exists_and_left,exists_eq_left']
    simp [and_assoc,exists_and_left,arguments_iff]
    constructor
    · rintro ⟨_,_,name,⟨stop,rfl,rfl⟩ | ⟨start,lexical,_,args,rfl⟩⟩
      · exact .field active name stop
      · exact .method active name ⟨start,lexical⟩ args
    · intro h
      cases h with
      | plain off => simp [active] at off
      | field _ name end_ => exact ⟨_,_,name,.inl ⟨end_,rfl,rfl⟩⟩
      | method _ name open_ vals => exact ⟨_,_,name,.inr ⟨open_.1,open_.2,_,vals,rfl⟩⟩

end Applications


end ViveProofs.Parser
