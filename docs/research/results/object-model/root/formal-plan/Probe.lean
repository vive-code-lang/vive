import Vive.Core.FormalPlan
import Lean

open Lean

structure ProbeCase where
  name : String
  nodes : Nat
  candidates : Nat
  needs : Array Nat
  expected : Nat
  deriving FromJson

def procName (i : Nat) : String := "probe" ++ toString i

def summaries (c : ProbeCase) : Vive.Core.FormalPlan.Summaries :=
  (List.range c.nodes).map fun i =>
    let edges := ((List.range (c.nodes + 1)).filter (c.needs[i]!.testBit ·)).map fun j =>
      (if j < c.nodes then procName j else "absent", 0)
    (procName i, if c.candidates.testBit i then [(0, edges)] else [])

def observed (nodes : Nat) (plan : Vive.Core.FormalPlan.Plan) : Nat :=
  (List.range nodes).foldl (fun mask i =>
    if ((plan.lookup (procName i)).getD []).contains 0 then mask + 2^i else mask) 0

def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "one frozen case file required")
  let json ← IO.ofExcept (Json.parse (← IO.FS.readFile path))
  let cases ← IO.ofExcept (fromJson? json : Except String (Array ProbeCase))
  let mut emptyMisses := 0
  let mut retainMisses := 0
  for c in cases do
    unless c.needs.size == c.nodes do throw (IO.userError "invalid oracle shape")
    let original := summaries c
    let plans := [Vive.Core.FormalPlan.solve original,
                  Vive.Core.FormalPlan.solve original.reverse,
                  Vive.Core.FormalPlan.solve (original ++ [("independent",[(0,[])])])]
    for plan in plans do
      unless observed c.nodes plan == c.expected do
        throw (IO.userError (c.name ++ ": wrong abstract fixed-point answer"))
    unless ((plans[2]!.lookup "independent").getD []).contains 0 do
      throw (IO.userError "independent candidate lost")
    if c.expected != 0 then emptyMisses := emptyMisses + 1
    if c.expected != c.candidates then retainMisses := retainMisses + 1
  IO.println <| Json.compress <| Json.mkObj [
    ("cases",toJson cases.size),("actual_solver_queries",toJson (cases.size*3)),
    ("empty_plan_disagreements",toJson emptyMisses),
    ("retain_all_disagreements",toJson retainMisses),
    ("scope",toJson "finite abstract summary solver only; no source/native proof")]
