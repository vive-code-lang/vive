-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Optimize.EffectSummary
import Vive.Core.Optimize.Loops.Info

namespace Vive.Compiler.Package
open Core

private structure Copies where
  localNames : Std.HashSet String := {}
  budget : Nat := 0

/-- Price a callee and its dependencies once per object. Declining a copy
    leaves the entire ordinary call and its separately linked worker intact. -/
private def Copies.include? (s : Copies) (effects : EffectPlan) (deps : CheckedProc → List String)
    (first : String) : Option Copies := do
  let mut state := s
  let mut pending := [first]
  while !pending.isEmpty do
    let name := pending.head!
    pending := pending.tail!
    if state.localNames.contains name then continue
    let p ← effects.procedure? name
    guard (p.decl.nativeLeaf.isNone && !p.decl.cold && p.code.size ≤ state.budget)
    let summary := effects.summary name
    -- Including a local definition leaves evaluation at the call site.
    -- In particular, strict FP operations retain their environment and order.
    guard (!summary.mayDiverge && !summary.during.external)
    state := ⟨state.localNames.insert name, state.budget - p.code.size⟩
    pending := deps p ++ pending
  return state

/-- Keep small, checked dependencies of loop calls visible to the native
    compiler. An object can spend at most its original loop callers' combined
    instruction count. Public definitions still get their own objects. -/
def loopBodies (effects : EffectPlan) (deps : CheckedProc → List String)
    (boundaries : Std.HashSet String) (member : String) : Std.HashSet String := Id.run do
  let mut state : Copies := {}
  let mut pending := [member]
  let mut hot := #[]
  while !pending.isEmpty do
    let name := pending.head!
    pending := pending.tail!
    if state.localNames.contains name then continue
    state := {state with localNames := state.localNames.insert name}
    let some p := effects.procedure? name | continue
    let callees := deps p
    pending := callees.filter (!boundaries.contains ·) ++ pending
    unless callees.any boundaries.contains do continue
    let info := Loops.discover p
    if info.regions.isEmpty then continue
    state := {state with budget := state.budget + p.code.size}
    for h : pc in [:p.code.size] do
      if let .step (.call n ..) .. := p.code[pc] then
        if boundaries.contains n && info.directOwners[pc]! < info.regions.size then hot := hot.push n
  for n in hot do
    if let some next := state.include? effects deps n then state := next
  return state.localNames

end Vive.Compiler.Package
