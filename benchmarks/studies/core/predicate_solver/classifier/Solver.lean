import Vive.Values.CLI
import Vive.Values.Optimize.ByteClass

open Vive.Values ByteClass

@[extern "vive_profile_start"] opaque profileStart : IO Unit
@[extern "vive_profile_stop"] opaque profileStop : IO Unit

private def fromRows (rows : List (Nat × Nat)) (inc : Nat) : Class :=
  let (inside,outside) := rows.partition (·.2 == inc)
  let yes := compress (inside.map Prod.fst)
  let no := compress (outside.map Prod.fst)
  let exit := unique (outside.map Prod.snd)
  if no.length < yes.length then ⟨true,no,exit⟩ else ⟨false,yes,exit⟩

structure Query where
  name : String
  proc : CheckedProc
  byte : Nat
  inc : Nat
  pc : Nat
  want : Class

private def solve (role : String) (q : Query) : Class :=
  if role == "direct" then classify q.proc q.byte q.inc q.pc
  else if role == "interval" then fromRows (decisions q.proc q.byte q.inc q.pc) q.inc
  else fromRows ((List.range 256).map fun k => (k,resolve q.proc q.byte q.inc k.toUInt64 q.pc q.proc.code.size)) q.inc

def main (args : List String) : IO Unit := do
  let [role,count,file,name] := args | throw (IO.userError "expected role, repetitions, file and procedure")
  let some reps := count.toNat? | throw (IO.userError "expected a count")
  let p ← IO.ofExcept <| check (← readProgram file)
  let mut queries := #[]
  for proc in p.procs do
    if name == "-" || proc.decl.name == name then
      for found in analyze proc do
        let l := found.loop
        let q : Query := ⟨proc.decl.name,proc,l.entry.read.byte,l.inc,l.entry.read.compare,l.classes⟩
        unless solve "scalar" q == q.want && solve "interval" q == q.want && solve "direct" q == q.want do
          throw (IO.userError "different classifier outputs")
        let cells := spans q.proc q.byte q.inc q.pc 0 256
        IO.println s!"{q.name} {found.head} {found.latch} {cells.length} {repr q.want}"
        queries := queries.push q
  if queries.isEmpty then throw (IO.userError "no matched loops")
  let mut total := 0
  profileStart
  for _ in [:reps] do
    for q in queries do
      let c := solve role q
      unless c == q.want do throw (IO.userError "wrong classifier result")
      total := total + c.runs.length + c.exit.getD 0
  profileStop
  IO.println s!"queries {queries.size} repeats {reps} total {total}"

