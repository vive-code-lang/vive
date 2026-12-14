-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Frontend.Inputs
import Vive.Source.Headers
import Vive.Source.Headers.CoreBody
import Vive.Surface.Frame.Family.Block
import ViveProofs.CoreSyntax.Composition.Rows

/-! A column-zero physical header delimits an interval of original
    rows. Immediate headers occupy one logical row, explicit blocks continue
    through their first closing marker, and an indented template ends
    at the next column-zero row of code after its table. A top-level
    function starts its own stretch of Surface declarations. -/
namespace ViveProofs.CoreSyntax.Composition
open Vive.Surface.Frame (FamilyBody)

inductive Kind where
  | logical | immediate | nominal | assembly | table | procedure | frame | indented | namespace_ | function | instantiate
  deriving Repr, DecidableEq

/-- Choose the interval by its declaration kind. Grammar derivations
    still consume the complete row, including its visibility. -/
def kindWords (s : String) := match words false s with
  | "pub" :: ws => ws
  | ws => ws

private def bodyKind (s : String) : Kind :=
  if (Vive.Surface.lex "<header>" s 1).toOption.any (fun ts => (Vive.Source.Headers.coreBody? ts).isSome)
  then .procedure else .function

def classify (s : String) : Kind :=
  if s.trimLeft ≠ s then .logical
  else match kindWords s with
    | "asm"::"proc"::_ | "asm"::"fn"::_ => .assembly
    | "proc"::_ | "policy"::"proc"::_ =>
      if Vive.Source.structuredSlots (kindWords s) then bodyKind s else .procedure
    | "type"::_ | "packed"::_ => .nominal
    | "table"::_ => .table
    | "module"::_ | "map"::_ => .immediate
    | "frame"::_ => .frame
    | "codes"::_ | "fragment"::_ | "asm"::"fragment"::_ | "family"::_ | "static"::"for"::_ => .indented
    | "namespace"::_ => .namespace_
    | "instantiate"::_ => .instantiate
    | "fn"::_ | "policy"::"fn"::_ => bodyKind s
    | "extern"::_ =>
      if Vive.Source.Headers.providerFrame s.toSubstring then .immediate else .logical
    | "method"::_ | "bind"::_ | "bytefields"::_ => .immediate
    | ws => if Vive.Frontend.Inputs.nominalHead ws then .nominal else .logical

def interior (s : String) := s.trimLeft != s || (words false s).isEmpty || words false s == ["]"]

/-- Slash comments can contain unmatched parentheses across rows.
    Use the lexer’s view for boundaries and retain the authored text. -/
def layoutRows (xs : List String) :=
  if xs.any (·.contains '/') then Vive.Source.Comments.templateRows (printRows xs) else xs.toArray

private def afterHeader (hd : String) (xs : List String) (boundary : String → Bool) (depth : String → Nat → Nat) :=
  let input := layoutRows (hd::xs)
  FamilyBody.seek input boundary depth 1 (Vive.Source.Rows.nesting input[0]!.toSubstring 0)

private def indented (hd : String) (xs : List String) :=
  let input := layoutRows (hd::xs)
  let first := FamilyBody.groupEnd input 0
  let asm := Vive.Surface.Frame.FamilyDirective.assembly input[0]!.toSubstring
  FamilyBody.locate input (fun s => !interior s) first (.start asm) - 1

def throughEnd (rs : List String) := (rs.takeWhile fun s => words false s != ["end"]).length + 1

/-- Prepared groups end at the matching dedent. Authored groups keep
    their indentation and have no closing row. -/
private def groupWidth (rest : List String) : Nat := Id.run do
  let mut depth := 0
  let mut width := 0
  for row in rest do
    width := width + 1
    if Vive.Source.Bodies.isNamespace row.toSubstring then
      depth := depth + 1
    else if row == Vive.Source.Bodies.namespaceEnd then
      if depth == 0 then return width
      depth := depth - 1
  return indented "" rest

/-- A grouped entry list can precede either explicit exits or a body
    selected by the last row of the header. -/
private def declarationKind (hd : String) (rest : List String) :=
  let slice := hd.toSubstring
  if (Vive.Source.callableHead slice "proc" || Vive.Source.Bodies.functionHead slice) &&
      Vive.Source.Rows.nesting slice 0 != 0 then
    let row := ({} : Vive.Source.Rows.Cursor).row (printRows (hd::rest))
    match Vive.Source.Rows.openRow "<header>" row with
    | .ok (view,_) => classify view.slice.toString
    | .error _ => classify hd
  else classify hd

def width (hd : String) (rest : List String) :=
  match declarationKind hd rest with
  | .logical | .function =>
    afterHeader hd rest (fun row => decide (classify row ≠ Kind.logical)) FamilyBody.after - 1
  | .instantiate =>
    let rows := rest.takeWhile fun s => decide (classify s = Kind.logical)
    min rows.length (throughEnd rows)
  | .immediate =>
    if Vive.Source.Rows.nesting hd.toSubstring 0 == 0 then 0
    else FamilyBody.groupEnd (layoutRows (hd::rest)) 0 - 1
  | .nominal =>
    -- Keep indented fields with their header. A trailing blank row belongs
    -- outside a one-line physical declaration.
    let n := indented hd rest
    ((rest.take n).reverse.dropWhile fun s => (words false s).isEmpty).length
  | .assembly =>
    afterHeader hd rest (fun s => words false s == ["end"]) (fun s => Vive.Source.AssemblyText.selectorDepth s.toSubstring)
  | .procedure => afterHeader hd rest (fun s => words false s == ["end"]) FamilyBody.after
  | .frame | .table => (rest.takeWhile (fun s : String => !Vive.Source.Rows.topLevel s.toSubstring)).length
  | .indented => indented hd rest
  | .namespace_ => groupWidth rest

structure Part where
  head : String
  tail : List String
  deriving Repr, DecidableEq

def Part.source (p : Part) := p.head :: p.tail
def Part.text (p : Part) := printRows p.source

/-- A grouped heading consumes a contiguous prefix of physical rows. -/
def Part.continued (p : Part) :=
  if !p.head.contains '(' || p.head.contains '\n' then 0 else
  FamilyBody.groupEnd (layoutRows p.source) 0 - 1

def Part.heading (p : Part) : Part :=
  let n := p.continued
  ⟨printRows (p.head :: p.tail.take n),p.tail.drop n⟩

theorem Part.heading_covers (p : Part) :
    ∃ hs, p.heading.head = printRows hs ∧ hs ++ p.heading.tail = p.source :=
  ⟨p.head :: p.tail.take p.continued,rfl,by simp [heading,source]⟩

def collectRow (row : Vive.Source.Rows.Row) (out : Array String) := do
  let (view,stop) ← Vive.Source.Rows.grouped "<physical>" row
  return (out.push view.slice.toString,row.after.extent stop)

/-- Elide line comments before feeding a continued header or instruction
    to the Core word grammar. Other rows retain their spelling. -/
def Part.physical? (p : Part) : Option Part := do
  if !p.source.any (fun s => Vive.Source.Rows.nesting s.toSubstring 0 != 0) then return p
  let lines ← (Vive.Source.Rows.foldM p.text collectRow {} #[]).toOption
  let hd::rest := lines.toList | none
  return ⟨hd,rest⟩

def partition : List String → List Part
  | [] => []
  | h::t =>
    let n := width h t
    ⟨h,t.take n⟩ :: partition (t.drop n)
termination_by xs => xs.length

theorem partition_rows (ls : List String) : (partition ls).flatMap Part.source = ls := by
  fun_induction partition ls
  · rw [partition]; rfl
  · rename_i h t n ih
    rw [partition,List.flatMap_cons,Part.source]
    change h :: (t.take n ++ (partition (t.drop n)).flatMap Part.source) = h :: t
    rw [ih,List.take_append_drop]

theorem reconstruct (text : String) :
    printRows ((partition (rows text)).flatMap Part.source) = text := by
  rw [partition_rows,original_text]

def offset (ps : List Part) (i : Nat) := ((ps.take i).flatMap Part.source).length

private theorem enclosing {ps : List Part} (entry : ps[i]? = some p) :
    ∃ rest, ps.flatMap Part.source = (ps.take i).flatMap Part.source ++ (p.source ++ rest) := by
  induction ps generalizing i with
  | nil => simp at entry
  | cons head tail ih =>
    cases i with
    | zero => cases entry; exact ⟨tail.flatMap Part.source,by simp⟩
    | succ j =>
      obtain ⟨rest,h⟩ := ih (i := j) entry
      exact ⟨rest,by simp [h]⟩

theorem window (entry : (partition (rows text))[i]? = some p) :
    ((rows text).drop (offset (partition (rows text)) i)).take p.source.length = p.source := by
  have h := enclosing entry
  obtain ⟨rest,e⟩ := h
  let ps := partition (rows text)
  let prior := (ps.take i).flatMap Part.source
  have same : rows text = prior ++ (p.source ++ rest) := (partition_rows _).symm.trans e
  change ((rows text).drop prior.length).take p.source.length = _
  rw [same]
  simp

end ViveProofs.CoreSyntax.Composition
