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

/-- A chain of short-circuit checks on the same byte. -/
inductive Predicate where
  | atom (test : Test)
  | either (test : Test) (rest : Predicate)
  | both (test : Test) (rest : Predicate)

/-- The block reduction looks for any byte rejected by the original tests. -/
def Predicate.negate : Predicate → Predicate
  | .atom t => .atom t.flip
  | .either t rest => .both t.flip rest.negate
  | .both t rest => .either t.flip rest.negate

def Predicate.bounds : Predicate → List Arg
  | .atom t => [t.bound]
  | .either t rest | .both t rest => t.bound :: rest.bounds

def Predicate.repeated? : Predicate → Option Arg
  | .atom ⟨.eq,bound,_,true⟩ => some bound
  | _ => none

def Predicate.isAscii : Predicate → Bool
  | .atom t => t.isAscii
  | _ => false

/-- A uniform rejecting edge may be taken directly. With multiple targets,
    the scalar comparison at the first differing byte selects the actual edge. -/
inductive Rejections where
  | one (pc : Nat)
  | distinct
  deriving DecidableEq

def Rejections.add (exits : Rejections) (pc : Nat) : Rejections :=
  match exits with
  | .one first => if first == pc then exits else .distinct
  | .distinct => .distinct

structure Plan where
  view : Nat
  cursor : Nat
  value : Nat
  limit : Arg
  predicate : Predicate
  finish : Nat
  short : Nat
  rejections : Rejections
  unchanged : (limit :: predicate.bounds).all (fun a => a != .reg cursor && a != .reg value) = true

/-- A word scan replaces the whole test only if a differing byte leaves
    the loop. A second character class may still accept it. -/
def Plan.byteRun? (s : Plan) (region : Option Loops.Region) : Option (Arg × Nat) := do
  let key ← s.predicate.repeated?
  let .one miss := s.rejections | none
  let loop ← region
  guard (!loop.contains miss)
  return (key, miss)

private inductive Edge where
  | advance
  | compare (pc : Nat)
  | exit (pc : Nat)

private def edge (p : CheckedProc) (s : ByteScan.Source) (pc : Nat) : Edge :=
  if let some back := ByteScan.bump? p s.cursor pc then
    if back == s.head || (p.followJump back).val == s.head then .advance else .exit pc
  else if (ByteScan.testAt? p pc s.value).isSome then .compare pc
  else .exit pc

/-- One decision can accept or reject immediately and delegate its other
    outcome to the next comparison. -/
private def combine (test : Test) (yes no : Edge) (following : Nat → Option (Predicate × Rejections)) :
    Option (Predicate × Rejections) := do
  match yes,no with
  | .advance,.exit miss => return (.atom test,.one miss)
  | .advance,.compare next =>
    let (rest,miss) ← following next
    return (.either test rest,miss)
  | .exit finish,.compare next =>
    let (rest,miss) ← following next
    return (.both test.flip rest,miss.add finish)
  | _,_ => none

private def chain (p : CheckedProc) (s : ByteScan.Source) (pc : Nat) : Nat → Option (Predicate × Rejections)
  | 0 => none
  | fuel+1 => do
    let (test,yes,no) ← ByteScan.testAt? p pc s.value
    let left := edge p s yes
    let right := edge p s no
    let following := fun next => if pc < next then chain p s next fuel else none
    combine test left right following <|> combine (Test.flip test) right left following

/-- Follow the original read, comparisons, and unit advance from the loop head.
    A read failure and a comparison failure can have different successors. -/
def plan? (p : CheckedProc) (s : ByteScan.Source) : Option Plan := do
  guard (s.strict && s.readOnly)
  let (predicate,rejections) ← chain p s s.next p.code.size
  if fixed : (s.limit :: predicate.bounds).all (fun a => a != .reg s.cursor && a != .reg s.value) = true then
    return ⟨s.view,s.cursor,s.value,s.limit,predicate,s.finish,s.short,rejections,fixed⟩
  none

/-- When both failures return immediately and neither changed slot is visible,
    a slice predicate can refuse directly on a mismatch or a short view. -/
def Plan.terminal (s : Plan) (p : CheckedProc) (observed : List Nat) (reject : Nat) :=
  !observed.contains s.cursor && !observed.contains s.value &&
    [s.short,reject].all (fun dst => (p.code[dst]?).any (fun | .ret false => true | _ => false))

end Vive.Core.BytePredicates
