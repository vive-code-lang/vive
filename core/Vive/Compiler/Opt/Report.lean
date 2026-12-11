-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Lean.Data.Json

namespace Vive.Compiler.Opt
open Lean

structure Transition where
  pc : Nat
  next : Nat
  edge : String
  effect : String
  relation : String
  location : String
  source : String
  deriving BEq, ToJson

structure IncomingBound where
  «from» : Nat
  gap : Option Nat
  deriving ToJson

structure CertifiedGroup where
  words : Nat
  extents : Nat
  gap : Option Nat
  incoming : List IncomingBound
  deriving ToJson

/-- The reduction predicate needs the decision, without its derivation. -/
structure BoundDecision where
  pc : Nat
  location : String
  proved : Bool
  producer : String
  required : String

structure AccessReport extends BoundDecision where
  source : String
  guarded : Bool
  full : Bool
  availableProof : String
  evidence : List Transition
  certifiedGroups : List CertifiedGroup
  facts : List String
  predecessors : List Nat
  deriving ToJson

structure FPSite where
  procedure : String
  location : String
  operation : String
  pc : Option Nat
  deriving ToJson

structure Report where
  stage : String
  worker : String
  ssa : String
  instances : List (String × String)
  accesses : List AccessReport := []
  solver : Json := .null
  frontier? : Option Json := none
  default_fp_path? : Option (List FPSite) := none
  deriving ToJson

def Report.text (r : Report) (detail differenceBounds : Bool) : String := Id.run do
  let mut lines := #[r.ssa]
  if r.stage == "guards" then lines := lines.push r.solver.pretty
  if let some frontier := r.frontier? then lines := lines.push frontier.pretty
  if r.stage == "bounds" then
    lines := lines.push s!"solver {r.solver.compress}"
    for row in r.accesses do
      lines := lines.push s!"[{row.pc}] {row.location}  {row.required}  {row.producer}"
      lines := lines.push ("  available: " ++ String.intercalate ", " row.facts)
      if detail && !row.proved then
        if row.certifiedGroups.isEmpty then
          lines := lines.push (if differenceBounds then "  no certified group covers this relation" else "  difference-bounds disabled")
        for g in row.certifiedGroups do
          lines := lines.push s!"  guaranteed gap {(toJson g.gap).compress}, incoming {(toJson g.incoming).compress}"
      for e in row.evidence do
        lines := lines.push s!"  {e.effect} on {e.edge} [{e.pc}] {e.source}: {e.relation}"
  return String.intercalate "\n" lines.toList

end Vive.Compiler.Opt
