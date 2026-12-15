-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Optimize.LiteralBranches
import Vive.Core.SSA.Build

namespace Vive.Core.BooleanMasks

/-- Total comparison over existing scalar words. -/
structure Term where
  pc : Nat
  cmp : Cmp
  x : Arg
  y : Arg
  positive : Bool
  deriving DecidableEq

/-- If all comparisons in a group match, use its bit. Otherwise
    continue with the next group, up to the final comparison. -/
structure Group where
  bit : Bool
  first : Term
  more : List Term
  deriving DecidableEq

inductive Predicate where
  | bit (x : Bool)
  | chain (last : Term) (groups : List Group)

private def shared [DecidableEq α] (x y : α) :=
  withPtrEq x y (fun _ => decide (x = y)) (by intro h; simp [h])

/-- Add a terminal bit or another test of the first group when the
    other arm enters its shared suffix, as in (a && b) || c. -/
def extend? (test : Bool → Term) (side : Bool) : Predicate → Predicate → Option Predicate
  | .bit a,.bit b => if a == b then none else some (.chain (test (side == a)) [])
  | .bit a,.chain last rest => some (.chain last (⟨a,test side,[]⟩ :: rest))
  | .chain last (g::rest),.chain rhs suffix =>
    if shared last rhs && shared rest suffix then
      some (.chain last (⟨g.bit,test side,g.first :: g.more⟩ :: rest))
    else none
  | _,_ => none

def combine? (test : Bool → Term) (yes no : Predicate) :=
  extend? test true yes no <|> extend? test false no yes

structure Choice where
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
    return ⟨arm.dst,arm.finish,.bit (arm.value == 1)⟩
  | some (.step (.cmp cmp x y) l r) =>
    let yes ← built[l]?.join
    let no ← built[r]?.join
    guard (yes.dst == no.dst && yes.finish == no.finish)
    let value ← combine? (Term.mk pc cmp x y) yes.value no.value
    return {yes with value}
  | _ => none

@[inline] def Term.ready (read : Arg → Bool) (t : Term) := read t.x && read t.y

@[inline] def Predicate.ready (read : Arg → Bool) : Predicate → Bool
  | .bit _ => true
  | .chain last groups => groups.all (fun g => g.first.ready read && g.more.all (Term.ready read)) && last.ready read

/-- Candidates sharing a comparison end at the same last test.
    Select the earliest comparison per tail before checking operands
    or rendering. An unselected tail points past the procedure. -/
def build (p : CheckedProc) (wanted : Wanted) :
    Nat → Table → Array Nat → Table × Array Nat
  | 0, built, roots => (built,roots)
  | pc+1, built, roots =>
    match find? p wanted pc built with
    | none => build p wanted pc built roots
    | some x =>
      let roots := match p.code[pc]?, x.value with
        | some (.step (.cmp ..) ..), .chain last _ => roots.set! last.pc pc
        | _,_ => roots
      build p wanted pc (built.set! pc (some x)) roots

/-- Reading these operands at the first comparison requires no additional
    instruction. Calls, loads, guards and stores stop the recognition. -/
def choices (p : CheckedProc) (wanted : Wanted) : Table := Id.run do
  if wanted.isEmpty then return #[]
  let n := p.code.size
  let (built,roots) := build p wanted n (Array.replicate n none) (Array.replicate n n)
  let slots := p.decl.slots.toArray
  return built.mapIdx fun pc item => item.filter fun v =>
    (match v.value with
      | .chain last (_::_) => roots[last.pc]! == pc
      | _ => false) &&
      v.value.ready (fun | .lit _ => true | .reg i => p.occupiedAt pc i && slots[i]!.ty == .word)

end Vive.Core.BooleanMasks
