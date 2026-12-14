-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.IR.Program
import Vive.Core.Syntax.Alternatives
import Vive.Source.Clauses
import Vive.SourceSlots.Names

namespace Vive.Core.Syntax.Variants

/-- Resolve a quoted match operand to its slot. A protected role
    keeps its backticks in the physical slot name. -/
def matchSlot (word : String) :=
  if (SourceSlots.operandLabel? word).isSome then word else Source.memberName word

/-- A selected arm takes its payload from an owned value or borrows it from a shared view. The
    final miss is unreachable for a value constructed by any declared case. -/
def matchValue (records : List Record) (p : Proc) (line : Line) (name : String)
    (words : List String) : Result Proc := do
  let some s := p.slots.find? (·.name == name) | throw s!"unknown variant slot '{name}'"
  let .named n _ := s.ty.referent | throw s!"'{name}' must name a variant"
  let some r := records.find? (·.name == n) | throw s!"unknown variant '{n}'"
  let arms ← (alternatives words).mapM fun arm => do
    let (pattern,targets) ← Vive.Source.splitClause "->" arm
    let tag :: payload := pattern | throw "expected a case name"
    let [label] := targets | throw "each variant case requires one continuation"
    return (tag,payload,label)
  let count := arms.length
  let seen := Std.HashSet.ofList (arms.map Prod.fst)
  unless !r.cases.isEmpty && count == r.cases.length && r.cases.all (fun c => seen.contains c.1) do
    let missing := (r.cases.map Prod.fst).filter (!seen.contains ·)
    let why := if missing.isEmpty then "" else " (missing " ++ ", ".intercalate missing ++ ")"
    throw s!"match '{n}' must name every case exactly once{why}"
  let base := p.body.size
  let label := fun i => s!"case of {name} ({base},{i})"
  let mut proc := p
  for ((tag,payload,hit),i) in arms.zipIdx do
    let miss := label (min (i+1) (count-1))
    proc := {proc with
      labels := (label i,proc.body.size) :: proc.labels
      body := proc.body.push {line with content := ["case",name,SourceSlots.operandName tag] ++ payload ++ ["->",hit,miss]} }
  return proc

end Vive.Core.Syntax.Variants
