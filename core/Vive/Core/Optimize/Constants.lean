-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Analysis.WordFacts
import Vive.Core.SSA.Coalescing
import Vive.Core.SSA.Arguments
import Vive.Core.Optimize.Effects
import Vive.Core.Instantiation.Callees

namespace Vive.Core.Optimizer.WordPropagation

open Vive.Analysis

private abbrev Facts := SSA.Environment

private instance : BEq Facts where
  beq a b := a.size == b.size && a.toList.all fun (v,n) => b[v]? == some n

private def meet (a b : Facts) : Facts :=
  a.filter fun v n => b[v]? == some n

private def read (g : SSA.Graph) (pc : Nat) (facts : Facts) (a : Arg) : Arg :=
  match a with
  | .reg i =>
    match (g.valueAt? pc i).bind (SSA.Environment.read facts) with
    | some n => .lit n
    | none => g.operand pc a
  | .lit _ => a

private def same (g : SSA.Graph) (pc : Nat) (a b : Arg) : Bool :=
  match a,b with
  | .reg x,.reg y => (g.valueAt? pc x).any fun v => v != .vacant && g.valueAt? pc y == some v
  | _,_ => a == b

private def rewrite (g : SSA.Graph) (pc : Nat) (facts : Facts) (ins : Instr) : Instr × Bool := Id.run do
  let .step original yes no := ins | return (ins,false)
  let word := fun a => show StateM Bool Arg from do
    let r := read g pc facts a
    if r != a then set true
    return r
  let (op,changed) := (original.traverse (fun _ s => pure s) word).run false
  let folded := fun (o : Op) => ((.step o yes no : Instr),true)
  match op,original with
  | .bin f d a b, .bin _ _ x y =>
    if let some v := WordFacts.foldBin f a (if same g pc x y then a else b) then return folded (.set d v)
  | .cmp c a b, .cmp _ x y =>
    if let some ok := WordFacts.foldCmp c a (if same g pc x y then a else b) then
      return (.jump (if ok then yes else no), true)
  | .countZeros side d (.lit n), _ => return folded (.set d (.lit (side.count n)))
  | .select f d a b x y, _ =>
    if let some ok := WordFacts.foldCmp f a b then return folded (.set d (if ok then x else y))
  | _,_ => pure ()
  return (.step op yes no,changed)

private def bindResult (site : SSA.Site) (out : Facts) (pc slot : Nat) (n : UInt64) : Facts :=
  let v := SSA.Value.result pc slot true
  if site.results.contains v then out.insert v n else out

private def transfer (g : SSA.Graph) (pc : Nat) (s : Facts) (original : Instr)
    (rewritten : Instr) (exit : SSA.Exit) : Facts := Id.run do
  if exit == .preflight then return g.enter (.from pc exit) s
  let ok := exit == .success
  let mut out := s
  let site := g.sites[pc]!
  for v in site.results do
    if let .result _ _ side := v then
      if side == ok then out := out.erase v
  if ok then
    match rewritten with
    | .step (.set d (.lit n)) .. => out := bindResult site out pc d n
    | .step (.divmod q r (.lit a) (.lit b)) .. =>
      if b != 0 then out := bindResult site (bindResult site out pc q (a / b)) pc r (a % b)
    | _ => pure ()
    if let .step (.cmp .eq a b) .. := original then
      for (src,other) in [(a,b),(b,a)] do
        if let .reg i := src then
          if let some v := g.valueAt? pc i then
            if let .lit n := read g pc s other then out := out.insert v n
  return g.enter (.from pc exit) out

private def successors (q : CheckedProc) (pc : Nat) (s : Facts) : List (Nat × Facts) := Id.run do
  let ins := q.code[pc]!
  let (changed,_) := rewrite q.graph pc s ins
  let edge := fun (dst : Nat) exit => (dst,transfer q.graph pc s ins changed exit)
  match ins,changed with
  | .step (.cmp c a b) yes no,.jump _ =>
    -- Both outcomes may name the same successor. An equality on its true edge
    -- is usable only if this particular evaluation was folded to true.
    let x := read q.graph pc s a
    let y := if same q.graph pc a b then x else read q.graph pc s b
    let ok := (WordFacts.foldCmp c x y).getD false
    return [edge (if ok then yes else no) (if ok then .success else .refusal)]
  | _,.jump dst => return [edge dst .success]
  | _,.step op yes no =>
    let mut edges := [edge yes .success]
    if op.canTakeFailure then edges := edge no .refusal :: edges
    if op matches .call _ _ _ (_ :: _) then edges := edge no .preflight :: edges
    return edges
  | _,_ => return []

private def savedPair (code : Array Instr) (ins : Instr) : Option Instr := do
  let .step (.bank (.save s a)) next _ := ins | none
  let .step (.bank (.restore dst src)) yes _ ← code[next]? | none
  guard (s == src)
  return .step (.set dst a) yes yes

structure Plan (q : CheckedProc) where
  private states : Array (Option Facts)

def analyze (q : CheckedProc) : Option (Plan q) :=
  (forward q.code.size (q.graph.enter .entry {}) meet (successors q)).map Plan.mk

def Plan.valueAt (plan : Plan q) (pc : Nat) (a : Arg) : Arg :=
  (plan.states[pc]?.join).elim a fun f => read q.graph pc f a

def Plan.materialize (plan : Plan q) (inputs : InputPlan) : CheckedProc := Id.run do
  let mut code := q.code
  let mut changed := false
  for h : pc in [:q.code.size] do
    let original := q.code[pc]
    let (ins,edit) := match plan.states[pc]! with
      | some facts => rewrite q.graph pc facts original
      | none => (.ret false, !(original matches .ret false))
    if edit then
      changed := true
      code := code.set! pc ins
  let before := code
  for h : pc in [:before.size] do
    if let some ins := savedPair before before[pc] then
      changed := true
      code := code.set! pc ins
  if let some coalesced := SSA.coalesce q code then
    return q.withCode coalesced (inputs.getD · [])
  return if changed then q.withCode code (inputs.getD · []) else q

end Vive.Core.Optimizer.WordPropagation

namespace Vive.Core.Optimizer

def constants (q : CheckedProc) (inputs : InputPlan) : CheckedProc :=
  let q := if q.code.any (fun | .step (.call name _ _ _) .. => !(inputs.getD name []).isEmpty | _ => false)
    then q.withCode q.code (inputs.getD · []) else q
  (WordPropagation.analyze q).elim q (·.materialize inputs)

def prune (p : CheckedProc) : Result CheckedProc := do
  if p.code.isEmpty then return p
  let mask ← p.reachableMask
  let mut code := p.code
  let mut changed := false
  for h : pc in [:p.code.size] do
    if !mask[pc]! && !(p.code[pc] matches .ret false) then
      changed := true
      code := code.set! pc (.ret false)
  return if changed then p.withCode code else p

end Vive.Core.Optimizer
