-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.Family.Render
import Vive.Surface.Frame.Family.StaticWord
import Vive.Analysis.ResultOrder

/-! An assembly fragment can compute and select rows before rendering the
    literal instruction stream. The same selections can occur inside
    a literal instruction block. -/
namespace Vive.Surface.Frame.FamilyAssembly
open scoped Vive.Analysis.ResultOrder
open DeclarationFamily (Use)

def header (text : String) := Source.RowHead.begins text.toSubstring.trimLeft ["static"]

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

inductive Directive
  | binding (name value : String)
  | rows (selection : Family) (test : Option Bool)

def whenEnabled (enabled : Bool) : Family := ⟨#[],if enabled then #[#[]] else #[]⟩

def read (path line : String) (number : Nat) (env : Substitution.Bindings)
    (books : DeclarationFamily.BookSource) (previous : Option Bool) : Except String Directive := do
  let tokens := rowTemplate (← lexFrame path line number)
  let c : Cursor := {path,tokens,pos := 2}
  match FamilyDirective.operation tokens 0 with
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
  | "for" =>
    let (_,c) ← Pass.finish (Family.binders true <* expect "in") c
    let ts := selectionTokens env tokens c.pos
    let scope ← selectionScope books env ts[c.pos]!.text
    let (f,_) ← Pass.finish (familyHeader (some scope) <* expect "<eof>") {path,tokens := ts}
    return .rows f none
  | _ => failAt path tokens[1]!.toSite "S_SYNTAX" "expected an assembly selection or constant binding"

/-- Every output line selects one authored row under its local binding. -/
structure Pick (u : Use) where
  slot : Fin u.family.body.size
  indent : Nat
  env : Substitution.Bindings
  fits : indent ≤ FamilyBody.padding u.family.body[slot.val]!

/-- Instruction blocks and supplied fragment bodies retain their margins
    while the scheduler consumes any selectors inside them. -/
structure Margin where
  width : Nat := 0
  literal : Bool := false

def Margin.enter (keep : Margin) (line : String) (extra : Nat) : Margin :=
  ⟨keep.width + extra, keep.literal || Source.AssemblyText.header line.toSubstring⟩

def opens (rows : Array String) (i : Nat) (keep : Margin) :=
  let row := rows[i]!.toSubstring
  if !(FamilyDirective.invokes row || (!keep.literal && Source.AssemblyText.header row)) then false else
  let indent := FamilyBody.padding rows[i]!
  let j := FamilyBody.next rows (fun s =>
    !Source.AssemblyText.inside s.toSubstring indent || FamilyDirective.control s.toSubstring.trimLeft) (i+1)
  rows[j]?.any (fun s => FamilyBody.padding s > indent)

def directive (line : String) (pad indent : Nat) (keep : Margin) :=
  if !keep.literal then pad == indent && header line else FamilyDirective.control line.toSubstring.trimLeft

/-- At a declaration margin only an assembly declaration can open an
    instruction block. Leave all other declarations on their usual path. -/
def leafEnd? (lines : Array String) (i : Nat) (head := lines[i]!.toSubstring) : Option Nat := do
  guard (Source.RowHead.begins head ["private","asm"])
  let stop := FamilyBody.next lines (fun s =>
    s.trimLeft.front == 'e' && Source.lineTokens s.toSubstring == ["end"]) (i+1)
  guard (lines.any (fun s => FamilyDirective.control s.toSubstring.trimLeft) (i+1) stop)
  return stop

def leafUse (path : String) (lines : Array String) (i stop : Nat) (codes : Codes)
    (firstLine := i+1) (indent := 0) (bindings : Substitution.Bindings := {}) : Use :=
  { name := "", bindings, books := Thunk.pure (.ok codes),
    family := { parameters := #[], file := path, firstLine, body := lines.extract i stop,
                indent, arithmetic := .checked, statements := true, assembly := true } }

def request (block : Bool) (u : Use) (env : Substitution.Bindings) (i : Nat) (previous : Option Bool) :=
  if block then .ok (.rows (whenEnabled true) none)
  else read u.family.file u.family.body[i]! (u.family.firstLine+i) env u.books previous

/-- Traverse the declared intervals in source order. An inactive body
    contributes no picks and evaluates no nested directive. -/
def plan (u : Use) (bindings : Substitution.Bindings) (i stop indent : Nat)
    (out : Array (Pick u)) (previous : Option Bool := none) (keep : Margin := {}) : Except String (Array (Pick u)) := do
  if live : i < stop ∧ i < u.family.body.size then
    let family := u.family
    let line := family.body[i]!
    let number := family.firstLine+i
    let pad := FamilyBody.padding line
    let p : Pick u := ⟨⟨i,live.2⟩,min (indent-keep.width) pad,bindings,Nat.min_le_right ..⟩
    let block := opens family.body i keep
    let staged := directive line pad indent keep
    if !block && !staged then
      plan u bindings (i+1) stop indent (out.push p) none keep
    else if !block && pad != indent then
      failAt family.file (Site.atPosition number (pad+1)) "S_SYNTAX" "inconsistent assembly selection indentation"
    else
      match ← FamilyAssembly.request block u bindings i previous with
      | .binding key value =>
        plan u (bindings.insert key value) (i+1) stop indent out none keep
      | .rows selection test =>
        let first := FamilyBody.next family.body FamilyBody.content (i+1)
        let width := FamilyBody.padding (family.body[first]?.getD "")
        if first >= stop || width <= pad then
          failAt family.file (Site.atPosition number (pad+1)) "S_SYNTAX" "expected an indented static body"
        let limit := FamilyBody.next family.body (fun s => FamilyBody.content s && FamilyBody.padding s <= pad) (first+1)
        let next ← selection.rows.foldlM (init := if block then out.push p else out) fun acc row =>
          plan u (bindings.insertMany (Substitution.columns selection.names row)) first limit width acc none (if block then keep.enter line (width-indent) else keep)
        plan u bindings limit stop indent next test keep
  else return out
termination_by u.family.body.size - i
decreasing_by
  all_goals try omega
  all_goals
    have earlier := FamilyBody.next_ge family.body FamilyBody.content (i+1)
    have later := FamilyBody.next_ge family.body (fun s => FamilyBody.content s && FamilyBody.padding s <= pad) (first+1)
    dsimp only [pad,line,first,family] at earlier later
    omega

def schedule (u : Use) := plan u u.bindings 0 u.family.body.size u.family.indent #[]

/-- A fragment can supply a bare instruction to a block opened by its
    caller. Only declaration clauses and explicit pipes keep their own
    rendering outside an authored block. -/
def instruction (d : DeclarationFamily) (j : Nat) : Bool :=
  let line := d.body[j]!
  if FamilyDirective.invokes line.toSubstring then false
  else if d.literal.val.contains j then true
  else
    let row := line.toSubstring.trimLeft
    let head := (row.takeWhile fun c => !c.isWhitespace).toString
    FamilyBody.content line && row.front != '|' &&
      !["private", "target", "clobber", "operand", "instructions", "..body"].contains head

def Pick.line (pad : String) {u : Use} (p : Pick u) :=
  let d := {u.family with indent := p.indent}
  let j := p.slot.val
  if instruction u.family j then d.expandLiteral j p.env pad u.keys
  else d.expandRow j p.env pad u.keys

def render (u : Use) (pad : String) : Except String (List ExpandedRow) := do
  (← schedule u).toList.mapM (Pick.line pad)

end Vive.Surface.Frame.FamilyAssembly
