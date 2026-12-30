-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Instantiation.Selection
import Vive.Core.TypeBindings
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

private def children (terms : Terms) : Ty → List Ty
  | .var n => terms[n]?.toList
  | .named _ args => args
  | t => t.inner?.toList

/-- Follow sharing in both incoming types and the current equations.
    In particular, a new assignment must not close a cycle. -/
def mentions (names : List Ty) (t : Ty) (terms : Terms := {}) : Bool := Id.run do
  let mut pending := [t]
  let mut seen : Std.HashSet Ty := {}
  repeat
    let arg :: rest := pending | break
    pending := rest
    if seen.contains arg then continue
    if names.contains arg then return true
    seen := seen.insert arg
    pending := children terms arg ++ pending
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
      guard (assign && !mentions [.var n] t terms)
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

/-- Resolve equations inside constructors, not just chains of aliases.
    Cache each subterm once and reuse its value at every occurrence. The
    resulting graph is for dispatch only, never for printing a contract. -/
private def project (terms : Terms) (params : List Ty) : List (Option Ty) := Id.run do
  let mut pending := params
  let mut known : Std.HashMap Ty (Option Ty) := {}
  repeat
    let t :: rest := pending | break
    if known.contains t then
      pending := rest
      continue
    let args := children terms t
    let missing := args.filter (!known.contains ·)
    unless missing.isEmpty do
      pending := missing ++ pending
      continue
    let value := do
      let fields ← args.mapM (fun arg => known[arg]?.join)
      match t,fields with
      | .var _,[] => if params.contains t then none else some t
      | .var _,[a] => some a
      | .named name _,_ => some (.named name fields)
      | _,[a] => some (t.withInner a)
      | _,_ => some t
    known := known.insert t value
    pending := rest
  return params.map (fun p => known[p]?.join)

structure Arguments where
  entry : List (Option Ty)
  refined : List (Option Ty)
  equations : TypeBindings.Env

/-- A declaration may already require the same binding under another
    name for a type. Only use equalities entailed by the selected route;
    comparing the two calls must not solve any further variables. -/
def established (equations : TypeBindings.Env) (calls : List ProcInstance)
    (need : ProcInstance) : Bool := Id.run do
  unless calls.any (·.name == need.name) do return false
  let some terms := solve (equations.map (Ty.var ·.1)) (equations.map Prod.snd) | return false
  return calls.any fun call =>
    call.name == need.name && (solve call.types need.types terms false).isSome

/-- Record a caller expression where a parameter occurs in the written
    receiver or associated arguments. A later equation such as A = word
    can fix dispatch, but cannot replace that expression in a contract. -/
private def origins (pattern actual : List Ty) : TypeBindings.Env :=
  let record := fun (env : TypeBindings.Env) n t =>
    match env.lookup n with
    | none => (n,t) :: env
    | some prev =>
      if TypeGrowth.isGround prev && !TypeGrowth.isGround t then (n,t) :: env else env
  (pattern.zip actual).foldl (fun env (p,t) => TypeBindings.gather (m := Id) record env p t) []

/-- A match can fix some arguments without determining the entire
    receiver. Do not export a private family variable as a caller term. -/
def arguments? (methods : MethodLookup) (name : String) (f : InterfaceImpl) (types : List Ty)
    (guards : List ProcInstance) : Option Arguments := do
  let params := (List.range f.params.length).map fun i => Ty.var s!"#family{i}"
  let pattern := .named name params :: f.types params
  let terms ← solve pattern types
  guard (!overridden methods terms ⟨f.target,params⟩ && !guards.any (overridden methods terms))
  let written := origins pattern types
  let entry := params.map fun param => do
    let .var n := param | none
    if let some t := written.lookup n then return t
    let arg := resolve terms param
    guard (!mentions params arg)
    return arg
  let equations := terms.toList.filter fun (n,t) =>
    !params.contains (.var n) && !mentions params t
  return ⟨entry,project terms params,equations⟩

end Vive.Compiler.Package.Promises.Families
