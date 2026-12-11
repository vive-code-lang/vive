-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.Family.Header
import Vive.Surface.Frame.Family.StaticWord
import Vive.Surface.Frame.Substitution

/-! Evaluate static directives shared by declaration templates, generated
    tables and assembly fragments in their enclosing row environment. -/
namespace Vive.Surface.Frame

/-- Look up a selector in the enclosing row before introducing the next row’s binders. -/
def Family.Scope.inRows (codes : Codes) (env : Substitution.Bindings) : Family.Scope :=
  {codes, collection := fun k => env.getD k k}

namespace FamilyDirective

def bindToken (env : Substitution.Bindings) (t : Token) :=
  { t with text := if t.text.contains '{' then Substitution.text t.text env else env.getD t.text t.text }

/-- A condition or initializer occupies the rest of the physical row. -/
def operands (env : Substitution.Bindings) (tokens : Array Token) (start : Nat) :=
  (tokens.extract start (tokens.size-1)).map (bindToken env)

/-- Retain a collection name for the shared header reader. Values in
    a local literal or range still use the current row's bindings. -/
def selectionTokens (env : Substitution.Bindings) (tokens : Array Token) (start : Nat) :=
  if Identifier.valid tokens[start]!.text && !tokens[start+1]?.any (Family.explicitRange tokens[start]!) then tokens
  else tokens.mapIdx fun i t => if i < start then t else bindToken env t

def selectionScope (books : DeclarationFamily.BookSource) (env : Substitution.Bindings)
    (name : String) : Except String Family.Scope := do
  let codes ← if Identifier.valid name && (env.getD name name).front != '[' then books.get else pure {}
  return Family.Scope.inRows codes env

/-- A named table stores symbolic cells for its use site. Inline cells
    were already substituted, and code members retain their identity. -/
def contextualRows (scope : Family.Scope) (env : Substitution.Bindings) (name : String)
    (rows : Array (Array String)) :=
  let key := scope.collection name
  if !env.isEmpty && Identifier.valid name && (key.front == '[' || (scope.codes.namedRows? key).isSome) then
    rows.map fun row => row.map fun value => env.getD value value
  else rows

/-- Bind the selector in the enclosing scope. The selected row then
    shadows that scope in its body, including braced-only names. -/
def loop (books : DeclarationFamily.BookSource) (path : String) (tokens : Array Token)
    (env : Substitution.Bindings) : Except String Family := do
  let (b,c) ← Pass.finish (Family.loopHead true false) {path,tokens}
  let ts := selectionTokens env tokens c.pos
  let scope ← selectionScope books env ts[c.pos]!.text
  let (rows,_) ← Pass.finish (Family.selection (some scope) b.tuple b.fields.size <* expect "<eof>") {c with tokens := ts}
  return b.family (contextualRows scope env ts[c.pos]!.text rows)

inductive Action
  | binding (name value : String)
  | rows (selection : Family) (test : Option Bool)

def whenEnabled (enabled : Bool) : Family := ⟨#[],if enabled then #[#[]] else #[]⟩

def read (path line : String) (number : Nat) (env : Substitution.Bindings)
    (books : DeclarationFamily.BookSource) (previous : Option Bool) : Except String Action := do
  let tokens := rowTemplate (← lexFrame path line number)
  match operation tokens 0 with
  | "let" =>
    let (key,c) ← StaticWord.binder path tokens 0
    let value ← StaticWord.initializer books path (operands env tokens c.pos) tokens[0]!.toSite
    return .binding key value
  | "if" =>
    let n ← StaticWord.named books path (operands env tokens 2) tokens[0]!.toSite
    return .rows (whenEnabled (n != 0)) (some (n != 0))
  | "else" =>
    let _ ← Pass.finish (expect "<eof>") {path,tokens,pos := 2}
    let enabled ← StaticWord.otherwise path tokens[0]!.toSite previous
    return .rows (whenEnabled enabled) none
  | "for" => return .rows (← loop books path tokens env) none
  | _ => failAt path tokens[1]!.toSite "S_SYNTAX" "expected an assembly selection or constant binding"

end FamilyDirective
end Vive.Surface.Frame
