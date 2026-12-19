-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.SSA.GraphOrigin
import Vive.Core.Optimize.Sites
import Vive.Analysis.Flow.Solver
import Vive.Analysis.WordFacts
import Vive.Core.SSA.Arguments
import Vive.Core.SSA.Retained
import Vive.Core.SSA.WordFacts
import Vive.Core.Optimize.CallIndex

namespace Vive.Core.Optimizer.WordPropagation

open Vive.Analysis

private abbrev Facts := SSA.Environment

/-- For a stable word field, track equality facts under the first read
    of its path. Stability accounts for aliases and effects at the boundary.
    A rebinding, loop parameter or fresh loan has a different SSA identity. -/
private def repeatedFields (q : CheckedProc) (stable? : Option (Nat → Bool)) : Std.HashMap Nat SSA.Value := Id.run do
  let some stable := stable? | return {}
  if !q.decl.args.any Slot.sharedReferenceInput then return {}
  let arity := q.decl.args.length
  let types := q.decl.indexedSlots
  let mut first : Std.HashMap (SSA.Value × List Nat) (Nat × SSA.Value) := {}
  let mut fields : Std.HashMap Nat SSA.Value := {}
  for h : pc in [:q.graph.sites.size] do
    let .step (.scalar dst (.project source ⟨true,path⟩)) .. := q.graph.sites[pc].instruction | continue
    let some owner := source.input? | continue
    let .input i := owner | continue
    if i ≥ arity then continue
    let slots := types.get
    unless slots[i]!.sharedReferenceInput && slots[dst.home]!.ty == .word do continue
    let some result := dst.output? true | continue
    let key := (owner,path)
    if let some (origin,value) := first[key]? then
      if stable i then fields := (fields.insert origin value).insert pc value
    else
      first := first.insert key (pc,result)
  return fields

private structure Context where
  graph : SSA.Graph
  aliases : SSA.Substitution
  products : Thunk (Std.HashMap Nat UInt64)
  fields : Std.HashMap Nat SSA.Value

private def Context.make (q : CheckedProc) (inputs : InputPlan) (stable? : Option (Nat → Bool)) : Context := Id.run do
  let g := q.graph
  let aliases := if inputs.isEmpty then {} else g.retainedValues (inputs.getD · [])
  let products := Thunk.mk fun _ => (SSA.WordFacts.highProducts (SSA.WordFacts.contextOf q #[])).run' {}
  return ⟨g,aliases,products,repeatedFields q stable?⟩

private def Context.valueAt? (c : Context) (pc i : Nat) :=
  let v := c.graph.valueAt? pc i
  if c.aliases.isEmpty then v else v.map c.aliases.resolve

private def Context.enter (c : Context) (dst : Nat) (edge : SSA.Edge) (f : Facts) :=
  if c.graph.parameters.isEmpty then f else
    let params := c.graph.parametersFor dst edge
    if params.isEmpty then f
    else if c.aliases.isEmpty then SSA.assignParameters params edge f (fun _ => false) id
    else SSA.assignParameters params edge f c.aliases.contains c.aliases.resolve

@[inline] private def name? (c : Context) (pc : Nat) : Arg → Option SSA.Value
  | .reg i => c.valueAt? pc i
  | .lit _ => none

private def substitute (c : Context) (pc : Nat) (facts : Facts) (a : Arg) (name : Option SSA.Value) : Arg :=
  match a,name with
  | .reg i,some v => match facts.read v with
    | some n => .lit n
    | none => match v.home? with
      | some j => if i != j && c.valueAt? pc j == some v then .reg j else a
      | none => a
  | _,_ => a

private def read (c : Context) (pc : Nat) (facts : Facts) (a : Arg) : Arg :=
  substitute c pc facts a (name? c pc a)

/-- Folding can exploit a shared definition even when the two allocations
    differ. Retain both operands for emission if the operation survives. -/
@[inline] private def operands (c : Context) (pc : Nat) (facts : Facts) (x y : Arg) : Arg × Arg × Bool :=
  let v := name? c pc x
  let w := name? c pc y
  let same := v.any fun key => key != .vacant && w == some key
  (substitute c pc facts x v,substitute c pc facts y w,same)

private def rewrite? (g : Context) (pc : Nat) (facts : Facts) (ins : Instr) : Option Instr := Id.run do
  let .step original yes no := ins | return none
  let folded := fun (o : Op) => some (.step o yes no : Instr)
  match original with
  | .bin f d x y =>
    let (a,b,same) := operands g pc facts x y
    if let some v := WordFacts.foldBin f a (if same then a else b) then return folded (.set d v)
    if f matches .mulHi then
      if let some v := g.products.get[pc]? then return folded (.set d (.lit v))
    return if a == x && b == y then none else folded (.bin f d a b)
  | .cmp c x y =>
    let (a,b,same) := operands g pc facts x y
    if let some ok := WordFacts.foldCmp c a (if same then a else b) then
      return some (.jump (if ok then yes else no))
    return if a == x && b == y then none else folded (.cmp c a b)
  | _ => pure ()
  let word := fun a => show StateM Bool Arg from do
    let r := read g pc facts a
    if r != a then set true
    return r
  let (op,changed) := (original.traverse (fun _ s => pure s) word).run false
  match op with
  | .scalar d (.project ..) =>
    if let some value := g.fields[pc]? then
      if let some n := facts[value]? then return folded (.set d (.lit n))
  | .countZeros side d (.lit n) => return folded (.set d (.lit (side.count n)))
  | .select f d a b x y =>
    if let some ok := WordFacts.foldCmp f a b then return folded (.set d (if ok then x else y))
  | _ => pure ()
  return if changed then folded op else none

private def knownResult (ins : Instr) (slot : Nat) : Option UInt64 :=
  match ins with
  | .step (.set d (.lit n)) .. => if d == slot then some n else none
  | .step (.scalar d (.integer f (.lit a) (.lit b))) .. =>
    if d == slot && f.fn == .bits && f.dst == .word then f.eval a b else none
  | .step (.divmod q r (.lit a) (.lit b)) .. =>
    if b == 0 then none
    else if r == slot then some (a % b)
    else if q == slot then some (a / b) else none
  | _ => none

private def transfer (g : Context) (pc : Nat) (s : Facts) (original : Instr)
    (rewritten : Instr) (exit : SSA.Exit) : Facts := Id.run do
  if exit == .preflight then return s
  let ok := exit == .success
  let mut out := s
  for v in g.graph.sites[pc]!.results do
    let .result origin slot side := v | continue
    if side == ok then
      out := out.assign v (if ok && origin == pc then knownResult rewritten slot else none)
  if ok then
    if let .step (.cmp .eq a b) .. := original then
      for (src,other) in [(a,b),(b,a)] do
        if let .reg i := src then
          if let some v := g.valueAt? pc i then
            if let .lit n := read g pc s other then
              out := out.insert v n
              if let .result origin _ true := v then
                if let some value := g.fields[origin]? then out := out.insert value n
  return out

private def successors (q : CheckedProc) (c : Context) (pc : Nat) (s : Facts) : List (Nat × Facts) := Id.run do
  let ins := q.code[pc]!
  let .step op yes no := ins | return match ins with
    | .jump dst => [(dst,c.enter dst (.from pc .success) s)]
    | _ => []
  -- Only operations that refine a word fact need evaluation in the worklist.
  -- The final materializer visits all operand kinds once.
  let rewritten := match op with
    | .scalar _ (.project ..) => if c.fields.contains pc then (rewrite? c pc s ins).getD ins else ins
    | .scalar _ (.integer f ..) =>
      if f.fn == .bits && f.dst == .word then (rewrite? c pc s ins).getD ins else ins
    | .bin .. | .set .. | .divmod .. | .select .. | .countZeros .. => (rewrite? c pc s ins).getD ins
    | _ => ins
  let edge := fun dst exit =>
    (dst,c.enter dst (.from pc exit) (transfer c pc s ins rewritten exit))
  -- Both exits can target the same block, so retain the comparison outcome.
  if let .cmp f a b := op then
    let (x,y,same) := operands c pc s a b
    if let some ok := WordFacts.foldCmp f x (if same then x else y) then
      return [if ok then edge yes .success else edge no .refusal]
    -- Visit the refusal arm first when it appears to feed this join.
    -- Before the test, require a definition in the arm's own block
    -- to distinguish it from the preheader. The worklist is LIFO.
    if f == .eq && (c.graph.parametersAt pc).any (fun param =>
        param.inputs.any fun
          | .result site .. =>
              if no < pc then c.graph.heads[site]? == some no
              else no ≤ site && (site < yes || yes < no)
          | _ => false) then
      return [edge yes .success, edge no .refusal]
  let mut edges := [edge yes .success]
  let canRefuse := match rewritten with | .step o .. => o.canTakeFailure | _ => false
  if canRefuse then edges := edge no .refusal :: edges
  if let some dst := SSA.preflight? ins then edges := edge dst .preflight :: edges
  return edges

structure Plan (q : CheckedProc) where
  private context : Context
  private states : Array (Option Facts)

def analyze (q : CheckedProc) (inputs : InputPlan) (entry : SSA.Environment := {})
    (stable? : Option (Nat → Bool) := none) : Option (Plan q) :=
  let c := Context.make q inputs stable?
  (forward q.code.size (c.enter 0 .entry entry) SSA.Environment.meet (successors q c)).map (Plan.mk c)

def Plan.valueAt (plan : Plan q) (pc : Nat) (a : Arg) : Arg :=
  (plan.states[pc]?.join).elim a fun f => read plan.context pc f a

/-- A reachable restore has no word operand to rewrite. Fuse it with
    the preceding save using the word known at the save's own PC. -/
private def Plan.edit (p : Plan q) (pc : Nat) (ins : Instr) : Option Instr := Id.run do
  let some facts := p.states[pc]! | return if ins matches .ret false then none else some (.ret false)
  if let .step (.bank (.save slot a)) next _ := ins then
    if let some (.step (.bank (.restore dst src)) yes _) := q.code[next]? then
      if src == slot && p.states[next]!.isSome then
        return some (.step (.set dst (read p.context pc facts a)) yes yes)
  return rewrite? p.context pc facts ins

def Plan.materialize (plan : Plan q) (inputs : InputPlan) : CheckedProc := Id.run do
  let mut code := q.code
  let mut changed := false
  for h : pc in [:q.code.size] do
    if let some ins := plan.edit pc q.code[pc] then
      -- Carry a numeric read alias along with other edits. A register
      -- substitution alone leaves the value intact and needs no new graph.
      changed := changed || match q.code[pc],ins with
        | .step (.scalar _ (.integer _ a b)) .., .step (.scalar _ (.integer _ x y)) .. =>
          (a != x && (x matches .lit _)) || (b != y && (y matches .lit _))
        | _,_ => true
      code := code.set! pc ins
  if let some coalesced := SSA.coalesce q.decl code then
    return q.withCode coalesced (inputs.getD · [])
  return if changed then q.withCode code (inputs.getD · []) else q

theorem Plan.materialize_graph (plan : Plan q) (inputs : InputPlan) :
    (plan.materialize inputs).graph.From q.graph := by
  unfold Plan.materialize
  dsimp only [Id.run,bind,pure,Id.instMonad]
  split
  · exact .built _ _ _ _
  · split
    · exact .built _ _ _ _
    · exact .self

theorem Plan.materialize_decl (p : Plan q) (inputs : InputPlan) :
    (p.materialize inputs).decl = q.decl := by
  unfold Plan.materialize
  dsimp only [Id.run,bind,pure,Id.instMonad]
  split <;> first | rfl | (split <;> rfl)


private theorem revised (h : rewrite? g pc f raw = some op) : ¬Explicit op := by
  unfold rewrite? at h
  dsimp only [Id.run,bind,pure,Id.instMonad] at h
  intro tag
  repeat' first
    | solve | cases Option.some.inj h; cases tag
    | contradiction
    | split at h

private theorem edited (h : Plan.edit plan pc raw = some op) : ¬Explicit op := by
  unfold Plan.edit at h
  dsimp only [Id.run,bind,pure,Id.instMonad] at h
  intro tag
  repeat' first
    | exact revised h tag
    | solve | cases Option.some.inj h; cases tag
    | contradiction
    | split at h

private theorem emitted (q : CheckedProc) (inputs : String → List Nat) (flag : Bool)
    (old : SourcePC q.code code) :
    SourcePC q.code (match SSA.coalesce q.decl code with
      | some new_ => q.withCode new_ inputs
      | _ => if flag then q.withCode code inputs else q).code := by
  cases h : SSA.coalesce q.decl code
  · cases flag
    · exact .refl _
    · exact old.trans (.allocated ..)
  · exact (old.trans (.coalesce h)).trans (.allocated ..)

theorem Plan.materialize_sites (p : Plan q) (inputs : InputPlan) :
    SourcePC q.code (p.materialize inputs).code := by
  unfold Plan.materialize
  dsimp only [Id.run,bind,pure,Id.instMonad]
  apply emitted
  simp only [Std.Range.forIn'_eq_forIn'_range']
  apply SourcePC.loop' (init := (⟨false,q.code⟩ : MProd Bool _)) MProd.snd
  rintro i h ⟨b,rows⟩
  dsimp only
  split
  · exact .edit (edited (by assumption))
  · exact .refl _

end Vive.Core.Optimizer.WordPropagation

namespace Vive.Core.Optimizer

def constants (q : CheckedProc) (inputs : InputPlan) (stable? : Option (Nat → Bool) := none) : CheckedProc :=
  (WordPropagation.analyze q inputs (stable? := stable?)).elim q (·.materialize inputs)

end Vive.Core.Optimizer
