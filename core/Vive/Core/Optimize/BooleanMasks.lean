-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Optimize.LiteralBranches
import Vive.Core.SSA.Build

namespace Vive.Core.BooleanMasks

/-- Total comparisons over existing scalar values, with Boolean results. -/
inductive Predicate where
  | bit (x : Bool)
  | test (pc : Nat) (cmp : Cmp) (x y : Arg) (positive : Bool)
  | join (both : Bool) (l r : Predicate)
  deriving DecidableEq

def Predicate.shared (x y : Predicate) :=
  withPtrEq x y (fun _ => decide (x = y)) (by intro h; simp [h])

/-- Factor a suffix reached through both arms. For example, a false test
    of either a or b in (a && b) || c continues at the same test of c. -/
def extend? (test : Bool → Predicate) (side : Bool) (arm suffix : Predicate) : Option Predicate :=
  match arm with
  | .join both l r => if r.shared suffix then some (.join both (.join (!both) (test (side != both)) l) r) else none
  | _ => none

def combine? (test : Bool → Predicate) (yes no : Predicate) : Option Predicate :=
  match yes,no with
  | .bit a,.bit b => if a == b then none else some (test a)
  | .bit a,t => some (.join (!a) (test a) t)
  | t,.bit b => some (.join (!b) (test (!b)) t)
  | _,_ => extend? test true yes no <|> extend? test false no yes

structure Choice where
  lastTest : Option Nat
  dst : Nat
  finish : Nat
  value : Predicate

abbrev Table := Array (Option Choice)
abbrev Wanted := Std.HashSet SSA.Value

def find? (p : CheckedProc) (wanted : Wanted) (pc : Nat) (built : Table) : Option Choice := do
  match p.code[pc]? with
  | some (.jump j) => built[j]?.join
  | some (.step (.set ..) ..) =>
    let arm ← LiteralBranches.literalArm? p pc
    guard (arm.value == 0 || arm.value == 1)
    guard ((p.graph.valueAt? arm.finish arm.dst).any wanted.contains)
    return ⟨none,arm.dst,arm.finish,.bit (arm.value == 1)⟩
  | some (.step (.cmp cmp x y) l r) =>
    let yes ← built[l]?.join
    let no ← built[r]?.join
    guard (yes.dst == no.dst && yes.finish == no.finish &&
      (yes.lastTest.isNone || no.lastTest.isNone || yes.lastTest == no.lastTest))
    let value ← combine? (.test pc cmp x y) yes.value no.value
    return {yes with lastTest := yes.lastTest <|> no.lastTest <|> some pc, value}
  | _ => none

def Predicate.ready (read : Arg → Bool) : Predicate → Bool
  | .bit _ => true
  | .test _ _ x y _ => read x && read y
  | .join _ l r => l.ready read && r.ready read

/-- Each decision adds one comparison to an existing chain. When both
    children have comparisons, one is a suffix of the other and they
    have the same last test. Two candidates that use a common test thus
    have the same last test. Select one entry per tail before traversing
    the trees for readiness or rendering. -/
def build (p : CheckedProc) (wanted : Wanted) :
    Nat → Table → Array (Option Nat) → Table × Array (Option Nat)
  | 0, built, roots => (built,roots)
  | pc+1, built, roots =>
    match find? p wanted pc built with
    | none => build p wanted pc built roots
    | some x =>
      let roots := match p.code[pc]?, x.lastTest with
        | some (.step (.cmp ..) ..), some last => roots.set! last (some pc)
        | _,_ => roots
      build p wanted pc (built.set! pc (some x)) roots

/-- Reading these operands at the first comparison requires no additional
    instruction. Calls, loads, guards and stores stop the recognition. -/
def choices (p : CheckedProc) (wanted : Wanted) : Table := Id.run do
  if wanted.isEmpty then return #[]
  let n := p.code.size
  let (built,roots) := build p wanted n (Array.replicate n none) (Array.replicate n none)
  let slots := p.decl.slots.toArray
  return built.mapIdx fun pc item => item.filter fun v =>
    v.lastTest.any (fun k => roots[k]! == some pc) && (v.value matches .join ..) &&
      v.value.ready (fun | .lit _ => true | .reg i => p.occupiedAt pc i && slots[i]!.ty == .word)

end Vive.Core.BooleanMasks
