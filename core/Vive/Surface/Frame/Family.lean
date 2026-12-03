-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.Family.Pass
import Vive.Surface.Frame.Operands

namespace Vive.Surface.Frame

def bindName (bindings : Std.HashMap String String) (name : String) : String :=
  if name.contains '{' then Substitution.text name bindings else bindings.getD name name

/-- Instantiate one row while translating columns into the containing
    scope. Token line numbers and constructor metadata stay intact. -/
def bindRow (names values : Array String) (removed : Nat) (template : Array Token) :=
  let bindings := Substitution.environment names values
  template.map fun t => {t with text := bindName bindings t.text,column := t.column-removed}

/-- Emit each row together with the template and columns it came from. -/
def expandFamilies (path source : String) (imports : DeclarationFamilies := {}) : Except String (Option Expansion) := do
  let ⟨families,hidden,changed,emitted⟩ ← FamilyPass.prepare path source imports
  let mut expanded := changed
  let mut rows := emitted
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
