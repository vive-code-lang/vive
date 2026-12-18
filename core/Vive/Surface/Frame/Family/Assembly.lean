-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.Family.Output
import Vive.Surface.Frame.Family.Control
import Vive.Analysis.ResultOrder

/-! An assembly fragment can compute and select rows before rendering the
    literal instruction stream. The same selections can occur inside
    a literal instruction block. -/
namespace Vive.Surface.Frame.FamilyAssembly
open scoped Vive.Analysis.ResultOrder
open DeclarationFamily (Use)
open FamilyOutput (InstanceScope)

/-- Every output line selects one authored row under its local binding. -/
structure Pick (u : Use) where
  slot : Fin u.family.body.size
  indent : Nat
  env : InstanceScope
  fits : indent ≤ FamilyBody.padding u.family.body[slot.val]!
  consumed : Bool

/-- Instruction blocks and supplied fragment bodies retain their margins
    while the scheduler consumes any selectors inside them. -/
structure Margin where
  width : Nat := 0
  literal : Bool := false

def Margin.enter (keep : Margin) (line : String) (extra : Nat) : Margin :=
  ⟨keep.width + extra, keep.literal || Source.AssemblyText.header line.toSubstring⟩

def opens (d : DeclarationFamily) (i : Nat) (keep : Margin) : Bool := Id.run do
  if d.literal.val.operands.contains i then return false
  let head := d.head i
  let declaration := i == 0 && Source.RowHead.begins head.text ["asm"]
  if !(declaration || head.expands || (!keep.literal && head.instructions)) then return false
  let indent := head.padding
  for j in [i+1:d.body.size] do
    if d.literal.val.operands.contains j then continue
    let line := d.body[j]!.toSubstring
    if !Source.AssemblyText.inside line indent then return false
    if FamilyDirective.control (d.head j).text then return true
  return false

def directive (head : AssemblyHead) (indent : Nat) (keep : Margin) :=
  if keep.literal then FamilyDirective.control head.text else head.padding == indent && head.selects

/-- At a declaration margin only an assembly declaration can open an
    instruction block. Leave all other declarations on their usual path. -/
def leafEnd? (lines : Array String) (i : Nat) (head := lines[i]!.toSubstring) : Option Nat := do
  guard (Source.RowHead.begins head ["asm"])
  let stop := FamilyBody.seek lines (fun s =>
    s.trimLeft.front == 'e' && Source.lineTokens s.toSubstring == ["end"])
    (fun s => Source.AssemblyText.selectorDepth s.toSubstring) (i+1) (Source.Rows.nesting lines[i]!.toSubstring 0)
  guard (lines.any (fun s => FamilyDirective.control s.toSubstring.trimLeft) (i+1) stop)
  return stop

def leafUse (path : String) (lines : Array String) (i stop : Nat) (codes : Codes)
    (firstLine := i+1) (indent := 0) (env : InstanceScope := {}) : Use :=
  { name := "", bindings := env.values, keys := env.keys, author? := env.author?, books := Thunk.pure (.ok codes),
    family := { parameters := #[], file := path, firstLine, body := lines.extract i stop,
                indent, arithmetic := .checked, statements := true, assembly := true } }

def resume (d : DeclarationFamily) (i : Nat) :=
  match d.selectors.val.get[i]? with
  | some (_,some row) => row.1
  | _ => if d.literal.val.operands.contains (i+1) then FamilyBody.groupEnd d.body i else i+1

theorem resume_gt (d : DeclarationFamily) (live : i < d.body.size) : i < resume d i := by
  unfold resume
  split
  · rename_i row hit
    have eq := d.selector_eq i
    simp only [DeclarationFamily.selector,hit] at eq
    rw [eq]
    exact (FamilyBody.group_bounds live true).1
  · split
    · exact (FamilyBody.group_bounds live).1
    · exact Nat.lt_succ_self _

/-- A nested selector's continuation cannot close the enclosing block. -/
def boundary (d : DeclarationFamily) (pad i : Nat) : {j : Nat // i ≤ j} :=
  if live : i < d.body.size then
    let row := d.body[i]
    if (d.head i).padding <= pad && FamilyBody.content row then ⟨i,Nat.le_refl i⟩ else
    let stop := boundary d pad (resume d i)
    ⟨stop.val,Nat.le_trans (Nat.le_of_lt (resume_gt d live)) stop.property⟩
  else ⟨i,Nat.le_refl i⟩
termination_by d.body.size - i
decreasing_by have := resume_gt d live; omega

def books (u : Use) (env : InstanceScope) :=
  u.books.map fun loaded => loaded.map env.codes

def request (block : Bool) (u : Use) (env : InstanceScope) (i : Nat) (previous : Option Bool) :
    Except String FamilyDirective.Action := do
  if block then return .rows (FamilyDirective.whenEnabled true) none
  let ts := rowTemplate (← (u.family.selector i).2)
  FamilyDirective.readTokens u.family.file ts env.values (books u env) previous #[]

def plan (u : Use) (bindings : InstanceScope) (i stop indent : Nat)
    (out : Array (Pick u)) (previous : Option Bool := none) (keep : Margin := {}) : Except String (Array (Pick u)) := do
  if live : i < stop ∧ i < u.family.body.size then
    let family := u.family
    let line := family.body[i]!
    let number := family.firstLine+i
    let pad := (family.head i).padding
    let p : Pick u := ⟨⟨i,live.2⟩,min (indent-keep.width) pad,bindings,Nat.min_le_right ..,false⟩
    let block := opens family i keep
    let staged := !family.literal.val.operands.contains i && directive (family.head i) indent keep
    if !block && !staged then
      plan u bindings (i+1) stop indent (out.push p) none keep
    else if !block && pad != indent then
      failAt family.file (Site.atPosition number (pad+1)) "S_SYNTAX" "inconsistent assembly selection indentation"
    else
      let action ← FamilyAssembly.request block u bindings i previous
      let out := out.push {p with consumed := !block}
      match action with
      | .binding key value =>
        plan u (bindings.insert key value) (resume family i) stop indent out none keep
      | .rows selection test =>
        let first := FamilyBody.next family.body FamilyBody.content (resume family i)
        let width := FamilyBody.padding (family.body[first]?.getD "")
        if first >= stop || width <= pad then
          failAt family.file (Site.atPosition number (pad+1)) "S_SYNTAX" "expected an indented static body"
        let limit := (boundary family pad first).val
        let next ← (bindings.plan selection family.body).foldM out fun acc scope =>
          plan u scope (if block then i+1 else first) limit width acc none (if block then keep.enter line (width-indent) else keep)
        plan u bindings limit stop indent next test keep
  else return out
termination_by u.family.body.size - i
decreasing_by
  all_goals try omega
  all_goals
    have progress := resume_gt u.family live.2
    try omega
  all_goals
    have earlier := FamilyBody.next_ge family.body FamilyBody.content (resume family i)
    have later := (boundary family pad first).property
    dsimp only [pad,first,family] at earlier later
    first | omega | split <;> omega

def start (u : Use) : InstanceScope :=
  {values := u.bindings,keys := u.keys,source? := u.author?.map fun owner => (.declaration owner u.family.firstLine,u.family.body)}

def schedule (u : Use) := plan u (start u) 0 u.family.body.size u.family.indent #[]

/-- A fragment can supply a bare instruction to a block opened by its
    caller. Only declaration clauses and explicit pipes keep their own
    rendering outside an authored block. -/
def instruction (d : DeclarationFamily) (j : Nat) : Bool :=
  let line := d.body[j]!
  let row := d.head j
  if d.literal.val.operands.contains j || row.expands || row.text.front == '|' then false
  else if d.literal.val.contains j then true
  else
    let head := (row.text.takeWhile fun c => !c.isWhitespace).toString
    FamilyBody.content line &&
      !["asm", "target", "clobber", "operand", "instructions", "..body"].contains head

def Pick.line (pad : String) {u : Use} (p : Pick u) : Except String ExpandedRow :=
  let d := u.family
  let j := p.slot.val
  if p.consumed then .ok (d.selectionRow j p.env.keys)
  else if instruction u.family j then d.expandLiteral j p.env.values pad p.env.keys p.indent
  else d.expandRow j p.env.values pad p.env.keys (instance? := u.author?.bind (·.instance?)) (indent := p.indent)

def render (u : Use) (pad : String) : Except String (List ExpandedRow) := do
  (← schedule u).toList.mapM (Pick.line pad)

end Vive.Surface.Frame.FamilyAssembly
