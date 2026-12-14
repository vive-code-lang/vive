-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Resources.Threaded.Operation
import Vive.C.Resources.Declaration

/-! Read the entire recursive C function, including its start switch,
all loops, the original-base free and every numbered return dispatch. -/
namespace Vive.C.Resources.Threaded

open Scalar (Tokens)
open Read

/-- Entry and resume tables both number their cases from zero. -/
private def table (branch : Nat → Read α) : Read (List α) := do
  let entries ← many do
    let i ← after "case" number
    return (i,← after ":" (branch i))
  skip "} return;"
  entries.zipIdx.mapM fun ((i,value),expected) => do
    guard (i == expected)
    return value

def block (m : Mode) (i : Nat) : Read Loop := do
  skip (m.enter i ++ m.step i)
  let parts ← many (clause m)
  skip (m.leave i)
  let dest ← table fun _ => do
    let some pc := resumeID (← target "phase = 0;") | failure
    return pc
  return ⟨m,parts,dest⟩

/-- The first cast identifies the frame. Check its complete loop below. -/
private def loop (i : Nat) : Read Loop := fun ts => do
  let (name,tail) ← (named *> after ": base = ((" named) ts
  if name == Mode.sparse.cType then
    if let some result := block .sparse i ts then return result
  if name == Mode.dense.cType then
    if let some result := block .dense i ts then return result
  let m := Mode.cell name 1
  if let some (.number n :: _) := Scalar.Header.consume ("*)frame)->data; " ++ m.field "link[0]" ++ " = (uintptr_t)up | (") tail then
    return ← block (.cell name n) i ts
  block m i ts

def parse : Tokens → Option Program := complete do
  let name ← after "static void" named
  skip head
  let starts ← table fun i => equal Scalar.Parser.jump (label i "enter")
  let loops ← (List.range starts.length).mapM loop
  skip "}"
  return ⟨name,loops⟩

def read (texts : List String) (name : String) : Option (Program × Location) :=
  ((locate texts).filterMap (fun (ts,at_) => (parse ts).map (·,at_))).find? (·.1.name == name)

theorem issued (hit : read texts name = some (w,k)) :
    ∃ ts, Location.get? texts k = some ts ∧ parse ts = some w := by
  obtain ⟨⟨part,at_⟩,source,match_⟩ := List.mem_filterMap.mp (List.mem_of_find?_eq_some hit)
  obtain ⟨v,seen,same⟩ := Option.map_eq_some'.mp match_
  cases same
  exact ⟨part,located source,seen⟩

end Vive.C.Resources.Threaded
