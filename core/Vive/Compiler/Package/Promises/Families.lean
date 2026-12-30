-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Instantiation.Selection
import Vive.Core.TypeGrowth.Variables

/-! A method left open by admission can reach a parameterized implementation
    only if its receiver and associated arguments agree simultaneously. -/
namespace Vive.Compiler.Package.Promises.Families
open Core

private abbrev Terms := Std.HashMap String Ty

private def resolve (terms : Terms) (t : Ty) : Ty := Id.run do
  let mut out := t
  repeat
    let .var name := out | break
    let some next := terms[name]? | break
    out := next
  return out

/-- Do not form a cyclic assignment, even through an earlier equation. -/
private def occurs (terms : Terms) (name : String) (t : Ty) : Bool := Id.run do
  let mut pending := TypeGrowth.variables t
  let mut seen : Std.HashSet String := {}
  repeat
    let (n,_) :: rest := pending | break
    pending := rest
    if n == name then return true
    if seen.contains n then continue
    seen := seen.insert n
    if let some value := terms[n]? then pending := TypeGrowth.variables value ++ pending
  return false

/-- Compare the terms as written. Eager substitution can expand repeated
    parameters exponentially. An exact override must already follow from
    the equations, without assigning any remaining caller parameters. -/
private def solve (left right : List Ty) (known : Terms := {}) (assign := true) : Option Terms := do
  guard (left.length == right.length)
  let mut terms := known
  let mut pending := left.zip right
  let mut seen : Std.HashSet (Ty × Ty) := {}
  repeat
    let (l,r) :: rest := pending | break
    pending := rest
    let a := resolve terms l
    let b := resolve terms r
    if a == b || seen.contains (a,b) then continue
    seen := seen.insert (a,b)
    match a,b with
    | .var n,t | t,.var n =>
      guard (assign && !occurs terms n t)
      terms := terms.insert n t
    | .named m xs,.named n ys =>
      guard (m == n && xs.length == ys.length)
      pending := xs.zip ys ++ pending
    | _,_ =>
      let x ← a.inner?
      let y ← b.inner?
      guard (a.withInner y == b)
      pending := (x,y) :: pending
  return terms

private def overridden (methods : MethodLookup) (terms : Terms) (app : ProcInstance) :=
  (methods.lookup app.name).any fun row => row.targets.any fun (ts,_) =>
    (solve app.types ts terms false).isSome

/-- No match, an open family, or the arguments expressible at entry.
    Family variables are fresh and must not escape into caller coordinates. -/
def arguments? (methods : MethodLookup) (name : String) (f : InterfaceImpl) (types : List Ty)
    (guards : List ProcInstance) : Option (Option (List Ty)) := do
  let params := (List.range f.params.length).map fun i => Ty.var s!"#family{i}"
  let terms ← solve (.named name params :: f.types params) types
  guard (!overridden methods terms ⟨f.target,params⟩ && !guards.any (overridden methods terms))
  let args := params.map (resolve terms)
  if args.any (·.anyTerm (fun t => params.contains t)) then return none
  return some args

end Vive.Compiler.Package.Promises.Families
