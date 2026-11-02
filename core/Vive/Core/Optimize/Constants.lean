-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Analysis.WordFacts
import Vive.Core.IR.ValueIdentity
import Vive.Core.IR.WordOperands
import Vive.Core.Optimize.Effects
import Vive.Core.Instantiation.Callees

namespace Vive.Core.Optimizer

open Vive.Analysis

namespace WordPropagation

private structure State where
  words : WordFacts.Facts
  identities : IR.ValueIdentity.Facts
  deriving BEq, Inhabited

private def State.meet (a b : State) : State :=
  ⟨WordFacts.meet a.words b.words, IR.ValueIdentity.meet a.identities b.identities⟩

private def State.read (s : State) : Arg → Arg
  | .reg i =>
    let slot := IR.ValueIdentity.representative s.identities i
    WordFacts.substArg s.words (.reg slot)
  | a => a

@[specialize] private def rewrite (g : Arg → Arg) : Instr → Instr
  | .step op yes no =>
    let step := fun (o : Op) => (.step o yes no : Instr)
    match op.mapWordReads g with
    | o@(.bin f d a b) => step ((WordFacts.foldBin f a b).elim o (.set d))
    | o@(.cmp c a b) => (WordFacts.foldCmp c a b).elim (step o) fun ok => .jump (if ok then yes else no)
    | .countZeros side d (.lit n) => step (.set d (.lit (side.count n)))
    | o => step o
  | i => i

@[inline] private def transferWords (s : WordFacts.Facts) (op : Op) (ok : Bool)
    (changed : Unit → List Nat) : WordFacts.Facts :=
  match op with
  | .set d (.reg src) => s.setIfInBounds d s[src]?.join
  | .set d (.lit n) => s.setIfInBounds d (some n)
  | .move a b => (s.setIfInBounds a none).setIfInBounds b s[a]?.join
  | .cmp .eq a b => if ok then WordFacts.onEqual s a b else s
  | _ => (changed ()).foldl (fun facts i => facts.setIfInBounds i none) s

private def transfer (inputs : InputPlan) (s : State) (original : Instr) (op : Op) (ok : Bool) : State :=
  let changed := writes inputs s.words.size op ok
  let words := transferWords s.words op ok fun _ => changed
  match original, op with
  -- Keep the copy even when the rewritten source is a literal. Different
  -- literals on two paths can still establish the same equality at the join.
  | .step (.set d (.reg src)) .., _ => ⟨words, IR.ValueIdentity.copy s.identities d src⟩
  | _, .move src dst =>
    ⟨words, IR.ValueIdentity.forget (IR.ValueIdentity.copy s.identities dst src) [src]⟩
  | _, .cmp .eq (.reg i) (.lit n) | _, .cmp .eq (.lit n) (.reg i) =>
    if ok then
      ⟨(IR.ValueIdentity.members s.identities i).foldl (fun w j => w.setIfInBounds j (some n)) words,
       s.identities⟩
    else s
  | _, _ => ⟨words, IR.ValueIdentity.forget s.identities changed⟩

private def savedPair (code : Array Instr) : Instr → Instr
  | ins@(.step (.bank (.save s a)) next _) =>
    match code[next]? with
    | some (.step (.bank (.restore dst src)) yes _) => if s == src then .step (.set dst a) yes yes else ins
    | _ => ins
  | ins => ins

/-- Facts belong to the checked graph on which they were solved. Consumers
    can query the incoming value or materialize those reads at stable PCs. -/
structure Plan (q : CheckedProc) where
  private carrier : Type
  private read : carrier → Arg → Arg
  private states : Array (Option carrier)

@[specialize] private def solve [BEq α] [Inhabited α] (q : CheckedProc) (entry : α)
    (meet : α → α → α) (read : α → Arg → Arg) (step : α → Instr → Op → Bool → α) :
    Option (Plan q) :=
  let next := fun pc s =>
    let ins := q.code[pc]!
    Instr.edges (rewrite (read s) ins) s (step s ins)
  match forward q.code.size entry meet next with
  | some states => some ⟨α, read, states⟩
  | none => none

/-- The copy-free domain needs only the literal array. Both domains run the
    same edge solver, folds, and materializer. Only checked word copies create
    nontrivial identities. -/
def analyze (q : CheckedProc) (inputs : InputPlan) : Option (Plan q) :=
  let words := Array.replicate q.decl.slots.length none
  if q.code.any (fun i => i matches .step (.set _ (.reg _)) ..) then
    solve q (State.mk words IR.ValueIdentity.empty) State.meet State.read (transfer inputs)
  else
    solve q words WordFacts.meet WordFacts.substArg fun s _ op ok =>
      transferWords s op ok fun _ => writes inputs s.size op ok

def Plan.valueAt (plan : Plan q) (pc : Nat) (a : Arg) : Arg :=
  (plan.states[pc]?.join).elim a fun s => plan.read s a

def Plan.materialize (plan : Plan q) : CheckedProc :=
  let code := q.code.zipWith (fun ins s => s.elim (.ret false) (fun f => rewrite (plan.read f) ins)) plan.states
  {q with code := code.map (savedPair code)}

end WordPropagation

def constants (q : CheckedProc) (retained : InputPlan) : CheckedProc :=
  (WordPropagation.analyze q retained).elim q (·.materialize)

def prune (p : CheckedProc) : Result CheckedProc := do
  if p.code.isEmpty then return p
  let mask ← p.reachableMask
  return {p with code := p.code.zipWith (fun i live => if live then i else .ret false) mask}

end Vive.Core.Optimizer
