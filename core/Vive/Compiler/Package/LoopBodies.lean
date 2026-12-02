-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Optimize.Loops.Info

namespace Vive.Compiler.Package
open Core

private structure Copies where
  localNames : Std.HashSet String := {}
  budget : Nat := 0

/-- Price the whole owned part of an object. Calls across another object
    boundary can still use that worker's ordinary ABI. -/
private def Copies.include? (s : Copies) (graph : Std.HashMap String CheckedProc) (deps : CheckedProc → List String)
    (boundaries : Std.HashSet String) (first : String) : StateM (Std.HashSet String) (Option Copies) := do
  let mut state := s
  let mut pending := [first]
  while !pending.isEmpty do
    let name := pending.head!
    pending := pending.tail!
    if state.localNames.contains name then continue
    modify (·.insert name)
    let p := graph[name]!
    if p.decl.nativeLeaf.isSome || p.decl.cold || p.code.size > state.budget then return none
    state := ⟨state.localNames.insert name, state.budget - p.code.size⟩
    pending := (deps p).filter (!boundaries.contains ·) ++ pending
  return some state

/-- Calls inside natural loops and their callees can share a compilation
    unit. Visibility permits Clang to inline but never relocates evaluation
    or changes the checked effects. Bound growth by the original loop bodies. -/
def loopBodies (graph : Std.HashMap String CheckedProc) (deps : CheckedProc → List String)
    (boundaries : Std.HashSet String) (member : String) : StateM (Std.HashSet String) (Std.HashSet String) := do
  let mut state : Copies := {}
  let mut pending := [member]
  let mut hot := #[]
  while !pending.isEmpty do
    let name := pending.head!
    pending := pending.tail!
    if state.localNames.contains name then continue
    state := {state with localNames := state.localNames.insert name}
    let p := graph[name]!
    let callees := deps p
    if callees.isEmpty then continue
    pending := callees.filter (!boundaries.contains ·) ++ pending
    if p.decl.cold then continue
    let info := Loops.discover p
    if info.regions.isEmpty then continue
    let before := hot.size
    for h : pc in [:p.code.size] do
      if let .step (.call n ..) .. := p.code[pc] then
        if info.directOwners[pc]! < info.regions.size then hot := hot.push n
    if hot.size > before then state := {state with budget := state.budget + p.code.size}
  -- Breadth first gives direct loop calls priority over deeper wrappers.
  let mut seen : Std.HashSet String := {}
  let mut i := 0
  while i < hot.size && state.budget > 0 do
    let name := hot[i]!
    i := i+1
    if seen.contains name then continue
    seen := seen.insert name
    let p := graph[name]!
    modify (·.insert name)
    if p.decl.cold || p.decl.nativeLeaf.isSome then continue
    unless state.localNames.contains name do
      let some next ← state.include? graph deps boundaries name | continue
      state := next
    hot := hot ++ (deps p).toArray
  return state.localNames

end Vive.Compiler.Package
