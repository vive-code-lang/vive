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

def bound (env : Substitution.Bindings) (tokens : Array Token) (start : Nat) :=
  tokens.mapIdx fun i t =>
    if i < start then t
    else { t with text := if t.text.contains '{' then Substitution.text t.text env else env.getD t.text t.text }

/-- Retain a collection name for the shared header reader. Values in
    a local literal or range still use the current row's bindings. -/
def selectionTokens (env : Substitution.Bindings) (tokens : Array Token) (start : Nat) :=
  if Identifier.valid tokens[start]!.text && !tokens[start+1]?.any (Family.explicitRange tokens[start]!) then tokens
  else bound env tokens start

def selectionScope (books : DeclarationFamily.BookSource) (env : Substitution.Bindings)
    (name : String) : Except String Family.Scope := do
  let codes ← if Identifier.valid name && (env.getD name name).front != '[' then books.get else pure {}
  return Family.Scope.inRows codes env

/-- Bind the selector in the enclosing scope. The selected row then
    shadows that scope in its body, including braced-only names. -/
def loop (books : DeclarationFamily.BookSource) (path : String) (tokens : Array Token)
    (env : Substitution.Bindings) : Except String Family := do
  let (b,c) ← Pass.finish (Family.loopHead true false) {path,tokens}
  let ts := selectionTokens env tokens c.pos
  let scope ← selectionScope books env ts[c.pos]!.text
  let (rows,_) ← Pass.finish (Family.selection (some scope) b.tuple b.fields.size <* expect "<eof>") {c with tokens := ts}
  return b.family rows

inductive Action
  | binding (name value : String)
  | rows (selection : Family) (test : Option Bool)

def whenEnabled (enabled : Bool) : Family := ⟨#[],if enabled then #[#[]] else #[]⟩

def read (path line : String) (number : Nat) (env : Substitution.Bindings)
    (books : DeclarationFamily.BookSource) (previous : Option Bool) : Except String Action := do
  let tokens := rowTemplate (← lexFrame path line number)
  let c : Cursor := {path,tokens,pos := 2}
  match operation tokens 0 with
  | "let" =>
    let (_,c) ← StaticWord.binder path tokens 0
    let (key,n,_) ← StaticWord.read books path (bound env tokens c.pos) 0
    return .binding key n
  | "if" =>
    let condition := (bound env tokens 2).extract 2 (tokens.size-1)
    let n ← StaticWord.named books path condition tokens[0]!.toSite
    return .rows (whenEnabled (n != 0)) (some (n != 0))
  | "else" =>
    let _ ← Pass.finish (expect "<eof>") c
    let enabled ← StaticWord.otherwise path tokens[0]!.toSite previous
    return .rows (whenEnabled enabled) none
  | "for" => return .rows (← loop books path tokens env) none
  | _ => failAt path tokens[1]!.toSite "S_SYNTAX" "expected an assembly selection or constant binding"

end FamilyDirective
end Vive.Surface.Frame
