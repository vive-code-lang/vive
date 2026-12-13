-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.Family.Render
import Vive.Surface.Frame.Family.Control
import Vive.Analysis.ResultOrder

/-! An assembly fragment can compute and select rows before rendering the
    literal instruction stream. The same selections can occur inside
    a literal instruction block. -/
namespace Vive.Surface.Frame.FamilyAssembly
open scoped Vive.Analysis.ResultOrder
open DeclarationFamily (Use)

def header (text : String) := Source.RowHead.begins text.toSubstring.trimLeft ["static"]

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

def opens (d : DeclarationFamily) (i : Nat) (keep : Margin) : Bool := Id.run do
  if d.literal.val.operands.contains i then return false
  let row := d.body[i]!.toSubstring
  let declaration := i == 0 && Source.RowHead.begins row.trimLeft ["asm"]
  if !(declaration || FamilyDirective.invokes row || (!keep.literal && Source.AssemblyText.header row)) then return false
  let indent := FamilyBody.padding d.body[i]!
  for j in [i+1:d.body.size] do
    if d.literal.val.operands.contains j then continue
    let line := d.body[j]!.toSubstring
    if !Source.AssemblyText.inside line indent then return false
    if FamilyDirective.control line.trimLeft then return true
  return false

def directive (line : String) (pad indent : Nat) (keep : Margin) :=
  if !keep.literal then pad == indent && header line else FamilyDirective.control line.toSubstring.trimLeft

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
    (firstLine := i+1) (indent := 0) (bindings : Substitution.Bindings := {}) : Use :=
  { name := "", bindings, books := Thunk.pure (.ok codes),
    family := { parameters := #[], file := path, firstLine, body := lines.extract i stop,
                indent, arithmetic := .checked, statements := true, assembly := true } }

def resume (d : DeclarationFamily) (i : Nat) :=
  match d.selectors.val[i]? with
  | some (some row) => row.1
  | _ => if d.literal.val.operands.contains (i+1) then FamilyBody.groupEnd d.body i else i+1

theorem resume_gt (d : DeclarationFamily) (live : i < d.body.size) : i < resume d i := by
  unfold resume
  split
  · rename_i row hit
    have eq := d.selector_eq i
    simp only [DeclarationFamily.selector,hit] at eq
    rw [eq]
    exact (FamilyBody.group_bounds live).1
  · split
    · exact (FamilyBody.group_bounds live).1
    · exact Nat.lt_succ_self _

/-- A nested selector's continuation cannot close the enclosing block. -/
def boundary (d : DeclarationFamily) (pad i : Nat) : {j : Nat // i ≤ j} :=
  if live : i < d.body.size then
    let row := d.body[i]
    if FamilyBody.padding row <= pad && FamilyBody.content row then ⟨i,Nat.le_refl i⟩ else
    let stop := boundary d pad (resume d i)
    ⟨stop.val,Nat.le_trans (Nat.le_of_lt (resume_gt d live)) stop.property⟩
  else ⟨i,Nat.le_refl i⟩
termination_by d.body.size - i
decreasing_by have := resume_gt d live; omega

def request (block : Bool) (u : Use) (env : Substitution.Bindings) (i : Nat) (previous : Option Bool) :=
  if block then .ok (.rows (FamilyDirective.whenEnabled true) none)
  else FamilyDirective.read u.family.file (u.family.selector i).2 env u.books previous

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
    let block := opens family i keep
    let staged := !family.literal.val.operands.contains i && directive line pad indent keep
    if !block && !staged then
      plan u bindings (i+1) stop indent (out.push p) none keep
    else if !block && pad != indent then
      failAt family.file (Site.atPosition number (pad+1)) "S_SYNTAX" "inconsistent assembly selection indentation"
    else
      match ← FamilyAssembly.request block u bindings i previous with
      | .binding key value =>
        plan u (bindings.insert key value) (resume family i) stop indent out none keep
      | .rows selection test =>
        let first := FamilyBody.next family.body FamilyBody.content (resume family i)
        let width := FamilyBody.padding (family.body[first]?.getD "")
        if first >= stop || width <= pad then
          failAt family.file (Site.atPosition number (pad+1)) "S_SYNTAX" "expected an indented static body"
        let limit := (boundary family pad first).val
        let next ← selection.rows.foldlM (init := if block then out.push p else out) fun acc row =>
          plan u (bindings.insertMany (Substitution.columns selection.names row)) (if block then i+1 else first) limit width acc none (if block then keep.enter line (width-indent) else keep)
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
    dsimp only [pad,line,first,family] at earlier later
    first | omega | split <;> omega

def schedule (u : Use) := plan u u.bindings 0 u.family.body.size u.family.indent #[]

/-- A fragment can supply a bare instruction to a block opened by its
    caller. Only declaration clauses and explicit pipes keep their own
    rendering outside an authored block. -/
def instruction (d : DeclarationFamily) (j : Nat) : Bool :=
  let line := d.body[j]!
  let row := line.toSubstring.trimLeft
  if d.literal.val.operands.contains j || FamilyDirective.invokes line.toSubstring || row.front == '|' then false
  else if d.literal.val.contains j then true
  else
    let head := (row.takeWhile fun c => !c.isWhitespace).toString
    FamilyBody.content line &&
      !["asm", "target", "clobber", "operand", "instructions", "..body"].contains head

def Pick.line (pad : String) {u : Use} (p : Pick u) :=
  let d := u.family
  let j := p.slot.val
  if instruction u.family j then d.expandLiteral j p.env pad u.keys p.indent
  else d.expandRow j p.env pad u.keys (indent := p.indent)

def render (u : Use) (pad : String) : Except String (List ExpandedRow) := do
  (← schedule u).toList.mapM (Pick.line pad)

end Vive.Surface.Frame.FamilyAssembly
