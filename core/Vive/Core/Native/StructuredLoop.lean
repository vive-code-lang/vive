-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.DeferredIndex
import Vive.Core.Native.Instructions
import Vive.Core.Native.Debug
import Vive.Core.Optimize.StructuredLoop.Plan
import Vive.Core.Optimize.CountedAccess.Plan

open Vive.C (Statement label go)

namespace Vive.Core.Native
open Instructions

/-- Copy the successful checked spine in execution order. A side exit still
    names its original checked instruction and retains the current frame. -/
private def Emitter.copyLap (e : Emitter) (cleanups : List (List Nat)) (mode : Optimizer.Body)
    (loop : Loops.Spine e.proc) (name : Nat → String) (close : Statement)
    (redirect : Nat → Statement → Statement := fun _ s => s)
    (counted : Option (CountedAccess.Loop e.proc e.storedWords) := none) : Result Statement := do
  let reads : GuardedAccess.Sites e.proc e.elisions.descriptors := counted.elim {} GuardedAccess.lap
  let rows := counted.bind (·.rows)
  let narrow := Std.HashSet.ofList (rows.toList.flatMap (·.narrow))
  let tests := Std.HashSet.ofList (rows.toList.flatMap (·.tests))
  let products := deferredIndex fun _ => counted.elim #[] (·.fittedProducts)
  let windows := Std.HashSet.ofList (counted.toList.flatMap fun c => c.windows.map (·.pc))
  let steps ← loop.pcs.mapIdxM fun ordinal pc => do
    let stmt ← match e.proc.code[pc]! with
      | .step op yes no => do
        if tests.contains pc then pure (Statement.jump (name yes))
        else
          let plan := Instructions.arithmetic op ordinal (ordinal+1) fun i => (products.get[i]?).getD false
          let stmt ← emitOp e cleanups pc op yes no mode reads[pc]? (narrow.contains pc) (windows.contains pc) plan
          pure (stmt.retarget (label yes) (name yes))
      | .jump next => pure (Statement.jump (name next))
      | _ => throw "terminal instruction on a certified loop spine"
    return e.atPC pc (Statement.mark (name pc) ++ " " ++ redirect pc stmt)
  return Statement.join "\n" (steps ++ [e.atPC loop.latch (Statement.mark (name loop.latch) ++ " " ++ redirect loop.latch close)])

def Emitter.structuredLap (e : Emitter) (cleanups : List (List Nat)) (mode : Optimizer.Body)
    (loop : StructuredLoop.Loop e.proc) : Result Statement := do
  let name := fun pc => s!"{label pc}_lap_{loop.head}"
  let body ← e.copyLap cleanups mode loop.toSpine name "continue;"
  let active := e.place loop.index ++ " < " ++ e.arg loop.limit
  -- A source call can reset the counter. Keep the C controlling expression
  -- constant so that nontermination remains observable.
  return Statement.join "\n" ["for (;;) {",
    "if (!(" ++ active ++ ")) " ++ go loop.finish, Statement.jump (name loop.first), body, "}"]

def Emitter.shortLap (e : Emitter) (cleanups : List (List Nat)) (mode : Optimizer.Body)
    (trip : StructuredLoop.ShortTrip e.proc) : Result Statement := do
  let index := e.place trip.index
  let bound := e.arg trip.limit
  let active := index ++ " < " ++ bound
  let name := fun (copy pc : Nat) => s!"{label pc}_short_{trip.head}_{copy}"
  let first ← e.copyLap cleanups mode trip.toSpine (name 0)
    ("if (" ++ active ++ ") " ++ Statement.jump (name 1 trip.first) ++ " " ++ go trip.finish)
  let second ← e.copyLap cleanups mode trip.toSpine (name 1) (go trip.finish)
  return Statement.join "\n" ["if (!(" ++ active ++ ")) " ++ go trip.finish,
    "if (" ++ bound ++ " - " ++ index ++ " > UINT64_C(2)) " ++ go trip.first,
    Statement.jump (name 0 trip.first), first, second]

private def countedLabel (head : Nat) (adjacent : Bool) (pc : Nat) :=
  label pc ++ (if adjacent then "_adjacent_" else "_bounded_") ++ toString head
def countedScalar (head : Nat) := label head ++ "_bounded_scalar"

def Emitter.countedGate (e : Emitter) (loop : CountedAccess.Loop e.proc e.storedWords)
    (scalar : Statement) : Statement := Id.run do
  let count := "(" ++ e.arg loop.limit ++ " - " ++ e.place loop.index ++ ")"
  let active := e.place loop.index ++ " < " ++ e.arg loop.limit
  let needs := e.loops.remainingNeeds loop
  let checks := fun (adjacent : Bool) => needs.flatMap fun need =>
    match need with
    | .series view start width pitch rows =>
      [e.arg width ++ " != 0", e.windowsFit (e.place view) start width pitch rows]
    | .extent view bytes => [e.place view ++ ".len >= UINT64_C(" ++ toString bytes ++ ")"]
    | .product view width limit stride =>
      let pitch := if adjacent then width else match stride with
        | .lit n => n.toNat
        | _ => 0
      if 0 < width && width ≤ pitch then
        let len := e.place view ++ ".len"
        let cap := if width == pitch then len else s!"((uint64_t){len} + UINT64_C({pitch-width}))"
        [s!"{e.arg limit} <= {cap} / UINT64_C({pitch})"]
      else [s!"(unsigned __int128)({e.arg limit} - 1) * {e.arg stride} + {width} <= {e.place view}.len"]
    | .cursor view index stride =>
      let len := e.place view ++ ".len"
      let base := e.place index
      [base ++ " <= " ++ len, count ++ " <= (" ++ len ++ " - " ++ base ++ ") / UINT64_C(" ++ toString stride ++ ")"]
  let rows := loop.rows.toList.flatMap fun plan => plan.needs.map fun need =>
    let cap := match need.capacity with
      | .bytes view => e.place view ++ ".len"
      | .word arg => e.arg arg
    s!"{e.arg loop.limit} <= {cap} / UINT64_C({need.stride})"
  let gate := fun (adjacent : Bool) (matchStride : List String) =>
    let conditions := active :: (matchStride ++ checks adjacent ++ rows)
    "if (" ++ String.intercalate " && " conditions ++ ") " ++
      Statement.jump (countedLabel loop.head adjacent loop.head) ++ "\n"
  let adjacent := match loop.adjacent? with
    | none => ""
    | some pitches => gate true (pitches.map fun (stride,width) => s!"{e.arg stride} == UINT64_C({width})")
  return adjacent ++ gate false [] ++ Statement.mark (countedScalar loop.head) ++ " " ++ scalar

def Emitter.countedBody (e : Emitter) (plans : List (List Nat))
    (mode : Optimizer.Body)
    (redirect : Nat → Statement → Statement)
    (loop : CountedAccess.Loop e.proc e.storedWords) : Result Statement := do
  let series? := if e.debugInfo.isSome then none else loop.progression?
  let body := fun (adjacent : Bool) => show Result Statement from do
    let fast := countedLabel loop.head adjacent
    let test := "if (" ++ e.place loop.index ++ " < " ++ e.arg loop.limit ++ ") " ++
      Statement.jump (fast loop.first) ++ " " ++ go loop.finish
    match series? with
    | none =>
      let steps ← e.copyLap plans mode loop.toSpine fast (Statement.jump (fast loop.head)) redirect (some loop)
      return e.atPC loop.head (Statement.mark (fast loop.head) ++ " " ++ redirect loop.head test) ++ "\n" ++ steps
    | some series =>
      let again := fast loop.head ++ "_repeat"
      let init := "uint32_t vv_progress = " ++ e.arg series.origin ++ " + " ++
        e.place loop.index ++ " * " ++ e.arg series.pitch ++ ";"
      let assign := e.place series.dst ++ " = vv_progress & " ++ e.arg (.lit series.mask) ++ "; " ++ Statement.jump (fast series.next)
      let route := fun pc stmt => redirect pc (if pc == series.pc then assign else stmt)
      let tail := "vv_progress += " ++ e.arg series.pitch ++ "; " ++ Statement.jump again
      let steps ← e.copyLap plans mode loop.toSpine fast tail route (some loop)
      let head := e.atPC loop.head (Statement.mark again ++ " " ++ redirect loop.head test)
      return Statement.join "\n" [Statement.mark (fast loop.head) ++ " {",init,head,steps,"}"]
  let normal ← body false
  if loop.adjacent?.isSome then return (← body true) ++ "\n" ++ normal
  return normal

end Vive.Core.Native
