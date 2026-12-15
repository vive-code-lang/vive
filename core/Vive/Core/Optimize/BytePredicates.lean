-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Optimize.ByteScan
import Vive.Core.Optimize.Loops.Info
import Vive.Core.Optimize.PatternSteps

namespace Vive.Core.BytePredicates

abbrev Test := ByteScan.Test Arg

def Test.isAscii (t : Test) : Bool :=
  match t.cmp with
  | .lt => t.byteOnLeft && t.onTrue && t.bound == .lit 128
  | _ => false

def Test.flip (t : Test) : Test := {t with onTrue := !t.onTrue}

/-- A satisfied comparison decides whether to advance. Otherwise the
    next comparison runs, up to and including the final test. -/
structure Predicate where
  choices : List (Test × Bool)
  last : Test

def Predicate.negate (p : Predicate) : Predicate :=
  ⟨p.choices.map fun (test,accept) => (test,!accept), p.last.flip⟩

def Predicate.bounds (p : Predicate) : List Arg :=
  p.choices.foldr (fun c rest => c.1.bound :: rest) [p.last.bound]

def Predicate.key? : Predicate → Option (Arg × Bool)
  | ⟨[],⟨.eq,bound,_,eq⟩⟩ => some (bound,eq)
  | _ => none

def Predicate.isAscii (p : Predicate) := p.choices.isEmpty && p.last.isAscii

structure Plan extends ByteScan.Source where
  predicate : Predicate
  /-- Rejection at the final test. Only a single test can dispatch directly. -/
  lastReject : Nat
  unchanged : (limit :: predicate.bounds).all (fun a => a != .reg cursor && a != .reg value) = true

/-- A search replaces the whole test only if a rejected byte leaves
    the loop. Inlining defers region discovery until the equality is known. -/
@[macro_inline] def Plan.byteRun? (s : Plan) (region : Option Loops.Region) : Option ((Arg × Bool) × Nat) := do
  let key ← s.predicate.key?
  let loop ← region
  guard (!loop.contains s.lastReject)
  return (key, s.lastReject)

private inductive Edge where
  | advance
  | compare (pc : Nat)
  | exit (pc : Nat)

private def edge (p : CheckedProc) (s : ByteScan.Source) (key : Bool) (pc : Nat) : Edge :=
  if let some back := ByteScan.bump? p s.cursor pc key then
    if back == s.head || (p.followJump back).val == s.head then .advance else .exit pc
  else if (ByteScan.testAt? p pc s.value).isSome then .compare pc
  else .exit pc

private def chain (p : CheckedProc) (s : ByteScan.Source) (pc fuel : Nat)
    (choices : List (Test × Bool) := []) : Option (Predicate × Nat) :=
  match fuel with
  | 0 => none
  | fuel+1 => do
    let (test,yes,no) ← ByteScan.testAt? p pc s.value
    -- A word key can replay a guarded or commuted unit increment.
    -- Literal and compound tests retain their specialized lane loops.
    let key := pc == s.next && test.cmp == .eq && (test.bound matches .reg _)
    let left := edge p s key yes
    let right := edge p s key no
    -- Orient a terminal edge first and put the next comparison last.
    let (t,hit,rest) := if (left matches .compare _) || (right matches .advance)
      then (Test.flip test,right,left) else (test,left,right)
    match hit,rest with
    | .advance,.exit miss => return (⟨choices.reverse,t⟩,miss)
    | .compare _,_ => none
    | _,.compare next =>
      guard (pc < next)
      chain p s next fuel ((t,hit matches .advance) :: choices)
    | _,_ => none

/-- Follow the original read, comparisons, and unit advance from the loop head.
    A read failure and a comparison failure can have different successors. -/
def plan? (p : CheckedProc) (s : ByteScan.Source) : Option Plan := do
  guard (s.strict && s.readOnly)
  let (predicate,lastReject) ← chain p s s.next p.code.size
  if fixed : (s.limit :: predicate.bounds).all (fun a => a != .reg s.cursor && a != .reg s.value) = true then
    return ⟨s,predicate,lastReject,fixed⟩
  none

/-- When both failures return immediately and neither changed slot is visible,
    a slice predicate can refuse directly on a mismatch or a short view. -/
def Plan.terminal (s : Plan) (p : CheckedProc) (observed : List Nat) (reject : Nat) :=
  !observed.contains s.cursor && !observed.contains s.value &&
    [s.short,reject].all (fun dst => (p.code[dst]?).any (fun | .ret false => true | _ => false))

end Vive.Core.BytePredicates
