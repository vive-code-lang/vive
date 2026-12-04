-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Package.ABI
import Vive.ControlFlow.Reachable
import Vive.Core.SSA.WordFacts
import Vive.Core.StoredWordPlan
import Lean.Data.Json.FromToJson

namespace Vive.Compiler.Package
open Lean Core

structure WordContract where
  «when» : String
  slot : Nat
  low : Nat
  high : Nat
  wraps : Bool
  guards : List (Nat × Nat)
  deriving ToJson, FromJson

structure CallContract where
  name : String
  site : String
  ranges : List WordContract
  split : Bool
  spawn : Bool
  deriving FromJson

def WordContract.contains (r : WordContract) (lo hi : Nat) :=
  if r.wraps then hi ≤ r.high || r.low ≤ lo else r.low ≤ lo && hi ≤ r.high

/-- The host supplies raw words. Check the same interval and active constructor
    that an admitted Core caller must establish statically. -/
def WordContract.invalidInput (r : WordContract) : String :=
  let word := s!"x{r.slot}"
  let low := s!"{word} < UINT64_C({r.low})"
  let high := s!"{word} > UINT64_C({r.high})"
  let test := if r.low == 0 then high else if r.high == StoredWord.wordMax then low
              else "(" ++ low ++ (if r.wraps then " && " else " || ") ++ high ++ ")"
  String.intercalate " && " (r.guards.map (fun (i,tag) => s!"x{i} == UINT64_C({tag})") ++ [test])

def WordContract.accepts (r : WordContract) (words : Array (Option UInt64)) : Bool := Id.run do
  for (i,tag) in r.guards do
    if words[i]?.join != some tag.toUInt64 then return true
  let some value := words[r.slot]?.join | return false
  return r.contains value.toNat value.toNat

namespace Refinement

abbrev Contracts := Std.HashMap String CallContract

def declared (contracts : Contracts) (name edge : String) (index : Nat) : Option WordContract := do
  let c ← contracts[name]?
  c.ranges.find? (fun r => r.slot == index && r.when == edge && r.guards.isEmpty)

def sourceRange (p : CheckedProc) (contracts : Std.HashMap String CallContract)
    (pc slot : Nat) : Option WordContract := do
  let value ← p.graph.valueAt? pc slot
  let (decl,edge,index) ← match value with
    | .input i => pure (p.decl.name,"entry",i)
    | .result call home ok => do
      let .step (.call target _ args _) .. ← p.code[call]? | none
      let i ← args.findIdx? (· == home)
      pure (target,if ok then "ok" else "err",i)
    | _ => none
  declared contracts decl edge index

def prove (p : CheckedProc) (ctx : SSA.WordFacts.Context) (caps : Thunk (StoredWord.Plan p))
    (contracts : Std.HashMap String CallContract) (pc : Nat) (args : Array Nat) (r : WordContract) :
    StateM SSA.WordFacts.Cache Bool := do
  for (index,tag) in r.guards do
    let some home := args[index]? | return false
    let facts ← SSA.WordFacts.slotAt ctx pc home
    if tag < facts.low.toNat || facts.high.toNat < tag then return true
  let some slot := args[r.slot]? | return false
  if let some source := sourceRange p contracts pc slot then
    if !source.wraps && r.contains source.low source.high then return true
    if source.wraps && r.wraps && source.high ≤ r.high && r.low ≤ source.low then return true
  let facts ← SSA.WordFacts.slotAt ctx pc slot
  if r.contains facts.low.toNat facts.high.toNat then return true
  let hi := min facts.high.toNat ((caps.get.bound? pc slot).getD StoredWord.wordMax)
  return r.contains facts.low.toNat hi

def bounds (q : CheckedProc) (contracts : Contracts) (pc : Nat) : Arg → UInt64 × UInt64
  | .lit x => (x,x)
  | .reg i =>
    match sourceRange q contracts pc i with
    | some r => if !r.wraps then (r.low.toUInt64,r.high.toUInt64) else (0,UInt64.ofNat StoredWord.wordMax)
    | none => (0,UInt64.ofNat StoredWord.wordMax)

def comparison (q : CheckedProc) (contracts : Contracts) (known : Std.HashMap Nat Bool)
    (caps : Thunk (StoredWord.Plan q)) (pc : Nat) (op : Cmp) (a b : Arg) : Option Bool :=
  let (al,ah) := bounds q contracts pc a
  let (bl,bh) := bounds q contracts pc b
  (known[pc]?).orElse (fun _ => op.onIntervals al ah bl bh) |>.orElse
    (fun _ => caps.get.comparison? pc op a b)

@[inline] def targets (q : CheckedProc) (total : Std.HashSet String) (contracts : Contracts)
    (known : Std.HashMap Nat Bool) (caps : Thunk (StoredWord.Plan q)) (pc : Nat) : Option (List Nat) :=
  let ins := q.code[pc]!
  match ins with
  | .fault => none
  | .step (Op.cmp op a b) yes no =>
    let take := comparison q contracts known caps pc op a b
    some (take.elim [yes,no] (fun ok => [if ok then yes else no]))
  | .step (Op.call n _ _ []) yes _ =>
    some (if total.contains n then [yes] else ins.successors)
  | _ => some ins.successors

def query (own : Option CallContract) (n : Nat) (contracts : Contracts) : Instr → Option (CallContract × String × List Nat)
  | .ret success => own.map fun c => (c, if success then "ok" else "err", List.range n)
  | .step (Op.call target _ args _) .. => (contracts[target]?).map fun c => (c,"entry",args)
  | _ => none

def enforce (q : CheckedProc) (ctx : SSA.WordFacts.Context) (caps : Thunk (StoredWord.Plan q))
    (contracts : Contracts) (pc : Nat) (c : CallContract) (edge : String) (actuals : List Nat)
    (cache : SSA.WordFacts.Cache) (r : WordContract) : Result SSA.WordFacts.Cache := do
  if r.when != edge then return cache
  let (valid,next) := (prove q ctx caps contracts pc actuals.toArray r).run cache
  if valid then return next
  throw s!"{q.decl.body[pc]!.location}: {c.site}: cannot establish {edge} word {r.slot} in {r.low}..{r.high}; use a checked conversion"

def checkAt (q : CheckedProc) (ctx : SSA.WordFacts.Context) (caps : Thunk (StoredWord.Plan q))
    (contracts : Contracts) (own : Option CallContract) (pc : Nat) (cache : SSA.WordFacts.Cache) : Result SSA.WordFacts.Cache :=
  match query own q.decl.args.length contracts q.code[pc]! with
  | none => .ok cache
  | some (c,edge,actuals) => c.ranges.foldlM (enforce q ctx caps contracts pc c edge actuals) cache

end Refinement

/-- The Surface checked-failure continuation is distinct from either constructor.
    A split implementation must make that continuation unreachable. -/
def checkSplit (q : CheckedProc) (c : CallContract) (ctx : SSA.WordFacts.Context)
    (total : Std.HashSet String) (contracts : Std.HashMap String CallContract) : Result Unit :=
  let known := ((SSA.WordFacts.decisions ctx).run {}).1
  let caps := Thunk.mk fun _ => StoredWord.analyze q true
  match ControlFlow.reachableWith q.code.size (Refinement.targets q total contracts known caps) with
  | .ok _ => .ok ()
  | .error pc => .error s!"{q.decl.body[pc]!.location}: {c.site}: split-exit implementation can trap before producing a constructor"

/-- An unchecked Core producer or consumer must establish the declared domain.
    Optional cross-package optimization summaries supply no admission authority. -/
def checkRefinements (q : CheckedProc) (contracts : Std.HashMap String CallContract)
    (authoredCore : Bool) (parallel : Bool) : Result Unit := do
  let own := contracts[q.decl.name]?
  if let some c := own then
    if parallel && !c.spawn then throw s!"{q.decl.location}: {c.site} requires a spawn effect"
  unless authoredCore do return
  let ctx := SSA.WordFacts.contextOf q #[]
  let caps := Thunk.mk fun _ => StoredWord.analyze q true
  let mut cache : SSA.WordFacts.Cache := {}
  for pc in [:q.code.size] do
    cache ← Refinement.checkAt q ctx caps contracts own pc cache

/-- Preserve the checked frame while recording the outcome of a split contract. -/
def refineMember (surface : Std.HashSet String) (contracts : Std.HashMap String CallContract)
    (q : CheckedProc) (total : Std.HashSet String) : Result CheckedProc := do
  if surface.contains q.decl.name then
    if let some c := contracts[q.decl.name]? then
      if c.split then
        checkSplit q c (SSA.WordFacts.contextOf q #[]) total contracts
        return {q with excludesExplicitFault := true}
  return q

end Vive.Compiler.Package
