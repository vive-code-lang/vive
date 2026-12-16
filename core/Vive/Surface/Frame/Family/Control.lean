-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.Logical.Static.Elements

/-! Evaluate static directives shared by declaration templates, generated
    tables and assembly fragments in their enclosing row environment. -/
namespace Vive.Surface.Frame

/-- Look up a selector in the enclosing row before introducing the next row’s binders. -/
def Family.Scope.inRows (codes : Codes) (env : Substitution.Bindings) : Family.Scope :=
  {codes, bindings? := some env}

namespace FamilyDirective

def bindToken (sources : Array RowOrigin) (env : Substitution.Bindings) (ts : Array Token) (i : Nat) (t : Token) :=
  match RowBinding.bound? env t with
  | none => t
  | some value => if RowBinding.literal sources env ts i t then t else value

def expressionGroup (t : Token) :=
  t.text.front == '(' && t.text.back == ')' && (integerCell? t.text).isNone

/-- Each part belongs to the original operand. Its ordinal selects the
    supplying module at that character offset in the completed argument. -/
def expressionParts (t : Token) : Array Token :=
  if !expressionGroup t then #[t] else
  match lex "" t.text t.line with
  | .error _ => #[t]
  | .ok ts => ts.pop.map fun part =>
    {t with text := part.text, part := .grouped (part.column-1), width := if part.column == t.text.length then t.width else 0}

/-- A condition or initializer occupies the rest of the physical row. -/
def operands (sources : Array RowOrigin) (env : Substitution.Bindings) (tokens : Array Token) (start : Nat) :=
  let fields := tokens.extract start (tokens.size-1)
  let bound := fields.mapIdx fun i t => Logical.renderedName (bindToken sources env fields i t)
  if bound.any expressionGroup then bound.flatMap expressionParts else bound

/-- Keep a substituted minus sign with its numeral. Typed literals already form one cell. -/
@[inline] def rowNumber (t : Token) :=
  if t.text.front == '-' && (primitiveCell? t.text).isSome then
    {t with text := "(" ++ t.text ++ ")"}
  else t

structure Selector where
  tokens : Array Token
  env : Substitution.Bindings

/-- Keep a whole collection symbolic until the header reader selects it.
    Lists retain their original key for cell locations. Bind the components
    of a qualified path at their authored sites. -/
def selector (sources : Array RowOrigin) (env : Substitution.Bindings) (tokens : Array Token)
    (start : Nat) : Selector :=
  let first := tokens[start]!
  let whole := tokens[start+1]?.any (·.text == "<eof>")
  if whole && Identifier.valid first.text then ⟨tokens,env⟩
  else if Family.bracedName first.text && whole then
    let name := Family.unbraced first.text
    match Substitution.interpolation env name false with
    | none => ⟨tokens,env⟩
    | some value =>
      if value.front == '[' then ⟨tokens,env.insert first.text value⟩
      else
        let key := Source.memberName name
        ⟨tokens.set! start {first with text := key},env.insert key value⟩
  else if whole && first.text.front == '`' then
    -- A list uses the written key. Catalog lookup decodes the root.
    ⟨tokens,(env[first.text]?).elim {} (env.insert (Source.memberName first.text))⟩
  -- Substitute operands once. A decoded protected name must not then
  -- pick up the binding of a bare name with the same spelling.
  else ⟨tokens.mapIdx (fun i t => if i < start then t else rowNumber (bindToken sources env tokens i t)),{}⟩

def selectionScope (books : DeclarationFamily.BookSource) (env : Substitution.Bindings)
    (name : String) (computed : Bool) : Except String Family.Scope := do
  let codes ← if computed || Family.namedSource name && (env.getD name name).front != '[' then books.get else pure {}
  return Family.Scope.inRows codes env

/-- Read a list argument with the same located cell parser as an inline
    list. Its token columns address the completed operand. -/
def selectionInput (env : Substitution.Bindings) (s : Cursor) : Except String (Cursor × Option String) := do
  let key := s.tokens[s.pos]!.text
  let value := env.getD key ""
  if value.front == '[' && s.tokens[s.pos+1]?.any (·.text == "<eof>") then
    let tokens ← lex key value 1
    return ({path := key,tokens},some key)
  return (s,none)

abbrev LoopInput := Family.Binders × Cursor

/-- Binders belong to the authored header. Each copy supplies its own selector. -/
def loopInput (path : String) (tokens : Array Token) : Except String LoopInput :=
  Pass.finish (Family.loopHead true false) {path,tokens}

def selectLoop (books : DeclarationFamily.BookSource) (head : LoopInput)
    (env : Substitution.Bindings) (sources : Array RowOrigin) : Except String Family := do
  let (b,c) := head
  let s := selector sources env c.tokens c.pos
  let scope ← selectionScope books s.env s.tokens[c.pos]!.text (Family.Range.computed s.tokens c.pos)
  let (input,argument?) ← selectionInput s.env {c with tokens := s.tokens}
  let (f,_) ← Pass.finish (b.select (some scope) <* expect "<eof>") input
  return {f with argument?}

/-- Bind the selector in the enclosing scope. The selected row then
    shadows that scope in its body, including braced-only names. -/
def loop (books : DeclarationFamily.BookSource) (path : String) (tokens : Array Token)
    (env : Substitution.Bindings) (sources : Array RowOrigin := #[]) : Except String Family := do
  selectLoop books (← loopInput path tokens) env sources

inductive Action
  | binding (name value : String)
  | rows (selection : Family) (test : Option Bool)

def whenEnabled (enabled : Bool) : Family := {names := #[], rows := if enabled then #[#[]] else #[]}

def readTokens (path : String) (tokens : Array Token) (env : Substitution.Bindings)
    (books : DeclarationFamily.BookSource) (previous : Option Bool) (sources : Array RowOrigin) : Except String Action := do
  match operation tokens 0 with
  | "let" =>
    let (key,c) ← StaticWord.binder path tokens 0
    let value ← StaticWord.initializer {codes := books} path (operands sources env tokens c.pos) tokens[0]!.toSite
    return .binding key value
  | "if" =>
    let n ← StaticWord.named {codes := books} path (operands sources env tokens 2) tokens[0]!.toSite
    let b ← n.condition path tokens[2]!.toSite
    return .rows (whenEnabled b) (some b)
  | "else" =>
    let _ ← Pass.finish (expect "<eof>") {path,tokens,pos := 2}
    let enabled ← StaticWord.otherwise path tokens[0]!.toSite previous
    return .rows (whenEnabled enabled) none
  | "for" => return .rows (← loop books path tokens env sources) none
  | _ => failAt path tokens[1]!.toSite "S_SYNTAX" "expected an assembly selection or constant binding"

def read (path : String) (input : Except String (Array Token)) (env : Substitution.Bindings)
    (books : DeclarationFamily.BookSource) (previous : Option Bool) (sources : Array RowOrigin := #[]) : Except String Action := do
  readTokens path (rowTemplate (← input)) env books previous sources

end FamilyDirective
end Vive.Surface.Frame
