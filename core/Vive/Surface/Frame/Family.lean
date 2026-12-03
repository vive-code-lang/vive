-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.Family.Lookup
import Vive.Surface.Frame.Family.Output
import Vive.Surface.Frame.Operands

namespace Vive.Surface.Frame

def bindName (bindings : Std.HashMap String String) (name : String) : String :=
  if name.contains '{' then Substitution.text name bindings else bindings.getD name name

/-- Instantiate one row while translating columns into the containing
    scope. Token line numbers and constructor metadata stay intact. -/
def bindRow (names values : Array String) (removed : Nat) (template : Array Token) :=
  let bindings := Substitution.environment names values
  template.map fun t => {t with text := bindName bindings t.text,column := t.column-removed}

def hasCodeLookup (line : Substring) : Bool :=
  Source.RowHead.begins line ["codes"] &&
    ((Source.lineTokens line).drop 2).contains "lookup"

/-- Emit each row together with the template and columns it came from. -/
def expandFamilies (path source : String) (imports : DeclarationFamilies := {}) : Except String (Option Expansion) := do
  let mut out : FamilyOutput.Buffer := {}
  let (lines,hidden) := Source.Comments.templateRows source
  let defines := fun (s : String) => FamilyDirective.defines s.toSubstring
  let families ← Collection.scope path lines hidden imports
  let mut expanded := false
  let mut i := 0
  while h : i < lines.size do
    let line := lines[i]
    if hidden.contains (i+1) then
      out := {out with rows:=out.rows.push ⟨line,{number := i+1}⟩}
      i := i+1
    else if hasCodeLookup line.toSubstring then
      let generated ← CodeLookup.expand path lines i
      out := {out with rows:=out.rows ++ generated.map (fun text => ⟨text,{number := i+1}⟩)}
      expanded := true
      i := i+1
    else if defines line then
      expanded := true
      i := FamilyBody.limit lines (i+1)
    else if FamilyDirective.starts line.toSubstring "instantiate" then
      let use ← DeclarationFamily.application path line (i+1) families
      out ← FamilyOutput.named use (i+1) out
      expanded := true
      i := i+1
    else if FamilyDirective.selection line.toSubstring then
      let block ← StaticBlock.read path lines i
      out ← FamilyOutput.selected path block out
      expanded := true
      i := block.body.stop
    else
      out := out.add ⟨line,{number := i+1}⟩
      i := i+1
  let mut rows := out.rows
  let invokes := fun (row : ExpandedRow) => FamilyDirective.invokes row.text.toSubstring
  if rows.any invokes then
    -- Family instantiation changes physical row numbers. Route fragment
    -- calls against the emitted text while retaining each original site.
    let hidden := if expanded then Source.Comments.hidden (Expansion.pack rows).source else hidden
    let mut output := #[]
    for h : j in [:rows.size] do
      let row := rows[j]
      if hidden.contains (j+1) then
        output := output.push row
        continue
      let mut stack := [(row,([] : List String))]
      while !stack.isEmpty do
        let (current,active) := stack.head!
        stack := stack.tail!
        if invokes current then
          expanded := true
          let origin := current.origin
          let file := origin.file.getD path
          let text := current.text
          let remap := LocatedMessage.locate (fun line => if line == origin.number then some origin else none) (some file)
          let ⟨n,fragment,bindings⟩ ← (DeclarationFamily.application file text origin.number families true).mapError remap
          let indentation := text.take (text.length-text.trimLeft.length)
          if active.contains n then
            let col := origin.column (indentation.length+1)
            failAt file (Site.atPosition origin.number col) "S_SYNTAX" s!"recursive statement fragment '{n}'"
          for k in (Array.range fragment.body.size).reverse do
            let part ← fragment.expandRow k bindings indentation
            stack := (part,n::active) :: stack
        else output := output.push current
    rows := output
  return if expanded then some (Expansion.pack rows) else none

end Vive.Surface.Frame
