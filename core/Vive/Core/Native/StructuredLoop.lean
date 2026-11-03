-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.Instructions
import Vive.Core.Optimize.StructuredLoop.Plan

open Vive.C (Statement)

namespace Vive.Core.Native
open Instructions

/-- Copy the successful checked spine in execution order. A side exit still
    names its original checked instruction and retains the current frame. -/
private def Emitter.copyLap (e : Emitter) (cleanups : List (List Nat)) (mode : Optimizer.Body)
    (loop : StructuredLoop.Loop e.proc) (name : Nat → String) (close : Statement) : Result Statement := do
  let mut lines := []
  for pc in loop.pcs do
    let stmt ← match e.proc.code[pc]! with
      | .step op yes no => do
        let stmt ← emitOp e cleanups pc op yes no mode
        pure (stmt.retarget (label yes) (name yes))
      | .jump next => pure (Statement.jump (name next))
      | _ => throw "terminal instruction on a certified loop spine"
    lines := (Statement.mark (name pc) ++ " " ++ stmt) :: lines
  return Statement.join "\n" (lines.reverse ++ [Statement.mark (name loop.latch) ++ " " ++ close])

def Emitter.structuredLap (e : Emitter) (cleanups : List (List Nat)) (mode : Optimizer.Body)
    (loop : StructuredLoop.Loop e.proc) : Result Statement := do
  let name := fun pc => s!"{label pc}_lap_{loop.head}"
  let body ← e.copyLap cleanups mode loop name "continue;"
  let active := e.place loop.index ++ " < " ++ e.arg loop.limit
  -- A source call can reset the counter. Keep the C controlling expression
  -- constant so that nontermination remains observable.
  return Statement.join "\n" ["\n#pragma clang loop unroll_count(8)", "for (;;) {",
    "if (!(" ++ active ++ ")) " ++ go loop.finish, Statement.jump (name loop.first), body, "}"]

def Emitter.shortLap (e : Emitter) (cleanups : List (List Nat)) (mode : Optimizer.Body)
    (trip : StructuredLoop.ShortTrip e.proc) : Result Statement := do
  let index := e.place trip.index
  let bound := e.place trip.bound
  let active := index ++ " < " ++ bound
  let name := fun (copy pc : Nat) => s!"{label pc}_short_{trip.head}_{copy}"
  let first ← e.copyLap cleanups mode trip.toLoop (name 0)
    ("if (" ++ active ++ ") " ++ Statement.jump (name 1 trip.first) ++ " " ++ go trip.finish)
  let second ← e.copyLap cleanups mode trip.toLoop (name 1) (go trip.finish)
  return Statement.join "\n" ["if (!(" ++ active ++ ")) " ++ go trip.finish,
    "if (" ++ bound ++ " - " ++ index ++ " > UINT64_C(2)) " ++ go trip.first,
    Statement.jump (name 0 trip.first), first, second]

end Vive.Core.Native
