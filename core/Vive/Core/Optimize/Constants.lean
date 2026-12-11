-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.SSA.GraphOrigin
import Vive.Core.Optimize.Sites
import Vive.Analysis.Flow.Solver
import Vive.Analysis.WordFacts
import Vive.Core.SSA.Arguments
import Vive.Core.SSA.Retained
import Vive.Core.SSA.WordFacts
import Vive.Core.Optimize.CallIndex
import Vive.Core.Instantiation.Callees

namespace Vive.Core.Optimizer.WordPropagation

open Vive.Analysis

private abbrev Facts := SSA.Environment

private instance : BEq Facts where
  beq a b := Id.run do
    if a.size != b.size then return false
    if a.isEmpty then return true
    for (v,n) in a do
      unless b[v]? == some n do return false
    return true

/-- Share the smaller environment until an incoming edge disagrees. -/
private def meet (a b : Facts) : Facts :=
  let (small,large) := if a.size ≤ b.size then (a,b) else (b,a)
  if small.isEmpty then small else
    small.fold (fun out v n => if large[v]? == some n then out else out.erase v) small

/-- For a stable word field, track equality facts under the first read
    of its path. Stability accounts for aliases and effects at the boundary.
    A rebinding, loop parameter or fresh loan has a different SSA identity. -/
private def repeatedFields (q : CheckedProc) (stable? : Option (Nat → Bool)) : Std.HashMap Nat SSA.Value := Id.run do
  let some stable := stable? | return {}
  if !q.decl.args.any Slot.sharedReferenceInput then return {}
  let args := q.decl.args.toArray
  let slots := q.decl.slots.toArray
  let mut first : Std.HashMap (SSA.Value × List Nat) (Nat × SSA.Value) := {}
  let mut fields : Std.HashMap Nat SSA.Value := {}
  for h : pc in [:q.graph.sites.size] do
    let .step (.scalar dst (.project source ⟨true,path⟩)) .. := q.graph.sites[pc].instruction | continue
    let some owner := source.input? | continue
    let .input i := owner | continue
    unless stable i && args[i]?.any Slot.sharedReferenceInput && slots[dst.home]!.ty == .word do continue
    let some result := dst.output? true | continue
    let key := (owner,path)
    if let some (origin,value) := first[key]? then
      fields := (fields.insert origin value).insert pc value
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
  if c.graph.parameters.isEmpty || (c.graph.parametersAt dst).isEmpty then f else
    let moves := c.graph.edgeArguments edge
    SSA.assignArguments f (if c.aliases.isEmpty then moves else moves.filterMap fun (dst,src) =>
      if c.aliases.contains dst then none else some (dst,c.aliases.resolve src))

private def read (c : Context) (pc : Nat) (facts : Facts) (a : Arg) : Arg :=
  match a with
  | .lit _ => a
  | .reg i => match c.valueAt? pc i with
    | none => a
    | some v => match SSA.Environment.read facts v with
      | some n => .lit n
      | none => match v.home? with
        | some j => if i != j && c.valueAt? pc j == some v then .reg j else a
        | none => a

private def same (c : Context) (pc : Nat) (a b : Arg) : Bool :=
  match a,b with
  | .reg x,.reg y => (c.valueAt? pc x).any fun v => v != .vacant && c.valueAt? pc y == some v
  | _,_ => a == b

private def rewrite (g : Context) (pc : Nat) (facts : Facts) (ins : Instr) : Instr × Bool := Id.run do
  let .step original yes no := ins | return (ins,false)
  let word := fun a => show StateM Bool Arg from do
    let r := read g pc facts a
    if r != a then set true
    return r
  let (op,changed) := (original.traverse (fun _ s => pure s) word).run false
  let folded := fun (o : Op) => ((.step o yes no : Instr),true)
  match op,original with
  | .scalar d (.project ..),_ =>
    if let some value := g.fields[pc]? then
      if let some n := facts[value]? then return folded (.set d (.lit n))
  | .bin f d a b, .bin _ _ x y =>
    if let some v := WordFacts.foldBin f a (if same g pc x y then a else b) then return folded (.set d v)
    if f matches .mulHi then
      if let some v := g.products.get[pc]? then return folded (.set d (.lit v))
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

private def transfer (g : Context) (pc : Nat) (s : Facts) (original : Instr)
    (rewritten : Instr) (exit : SSA.Exit) : Facts := Id.run do
  if exit == .preflight then return s
  let ok := exit == .success
  let mut out := s
  let site := g.graph.sites[pc]!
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
    | .scalar _ (.project ..) => if c.fields.contains pc then (rewrite c pc s ins).1 else ins
    | .bin .. | .set .. | .divmod .. | .select .. | .countZeros .. => (rewrite c pc s ins).1
    | _ => ins
  let edge := fun dst exit =>
    (dst,c.enter dst (.from pc exit) (transfer c pc s ins rewritten exit))
  -- Both exits can target the same block, so retain the comparison outcome.
  if let .cmp f a b := op then
    let x := read c pc s a
    let y := if same c pc a b then x else read c pc s b
    if let some ok := WordFacts.foldCmp f x y then
      return [if ok then edge yes .success else edge no .refusal]
  let mut edges := [edge yes .success]
  let canRefuse := match rewritten with | .step o .. => o.canTakeFailure | _ => false
  if canRefuse then edges := edge no .refusal :: edges
  if op matches .call _ _ _ (_ :: _) then edges := edge no .preflight :: edges
  return edges

private def savedPair (code : Array Instr) (ins : Instr) : Option Instr := do
  let .step (.bank (.save s a)) next _ := ins | none
  let .step (.bank (.restore dst src)) yes _ ← code[next]? | none
  guard (s == src)
  return .step (.set dst a) yes yes

structure Plan (q : CheckedProc) where
  private context : Context
  private states : Array (Option Facts)

def analyze (q : CheckedProc) (inputs : InputPlan) (entry : SSA.Environment := {})
    (stable? : Option (Nat → Bool) := none) : Option (Plan q) :=
  let c := Context.make q inputs stable?
  (forward q.code.size (c.enter 0 .entry entry) meet (successors q c)).map (Plan.mk c)

def Plan.valueAt (plan : Plan q) (pc : Nat) (a : Arg) : Arg :=
  (plan.states[pc]?.join).elim a fun f => read plan.context pc f a

def Plan.materialize (plan : Plan q) (inputs : InputPlan) : CheckedProc := Id.run do
  let mut code := q.code
  let mut changed := false
  for h : pc in [:q.code.size] do
    let original := q.code[pc]
    let (ins,edit) := match plan.states[pc]! with
      | some facts => rewrite plan.context pc facts original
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


private theorem revised (ok : rewrite g pc s raw = (op,true)) : ¬Explicit op := by
  unfold rewrite at ok
  dsimp only [Id.run,bind,pure,Id.instMonad] at ok
  intro tag
  repeat' first
    | solve | cases (Prod.mk.inj ok).1; cases tag
    | solve | cases (Prod.mk.inj ok).2
    | split at ok

private theorem changed (h : (rewrite g pc s raw).2 = true) : ¬Explicit (rewrite g pc s raw).1 :=
  revised (Prod.ext rfl h)

private theorem saved (ok : savedPair code op = some ins) : ¬Explicit ins := by
  unfold savedPair at ok
  split at ok <;> try contradiction
  obtain ⟨val,_,ok⟩ := Option.bind_eq_some.mp ok
  split at ok <;> try contradiction
  obtain ⟨_,_,ok⟩ := Option.bind_eq_some.mp ok
  cases Option.some.inj ok
  intro tag
  cases tag

private theorem emitted (q : CheckedProc) (inputs : String → List Nat) (flag : Bool)
    (old : SourcePC q.code code) :
    SourcePC q.code (match SSA.coalesce q code with
      | some new_ => q.withCode new_ inputs
      | _ => if flag then q.withCode code inputs else q).code := by
  cases h : SSA.coalesce q code
  · cases flag
    · exact .refl _
    · exact old.trans (.allocated ..)
  · exact (old.trans (.coalesce h)).trans (.allocated ..)

private theorem editNext {xs : List α} {edit : (x : α) → x ∈ xs → σ → Id (ForInStep σ)}
    (view : σ → Array Instr) (prior : SourcePC code (view init))
    (safe : ∀ x mem s, SourcePC (view s) (view (edit x mem s).run.value)) :
    SourcePC code (view (forIn' xs init edit).run) := prior.trans (.loop' view safe)

theorem Plan.materialize_sites (p : Plan q) (inputs : InputPlan) :
    SourcePC q.code (p.materialize inputs).code := by
  unfold Plan.materialize
  dsimp only [Id.run,bind,pure,Id.instMonad]
  apply emitted
  simp only [Std.Range.forIn'_eq_forIn'_range']
  apply editNext MProd.snd
  · dsimp only
    apply SourcePC.loop' (init := (⟨false,q.code⟩ : MProd Bool _)) MProd.snd
    rintro i h ⟨b,rows⟩
    dsimp only
    split
    · split
      · exact .edit (changed (by assumption))
      · exact .refl _
    · split <;> first | exact .refl _ | exact .refused
  rintro i h ⟨b,rows⟩
  dsimp only
  split
  · exact .edit (saved (by assumption))
  · exact .refl _

end Vive.Core.Optimizer.WordPropagation

namespace Vive.Core.Optimizer

def constants (q : CheckedProc) (inputs : InputPlan) (stable? : Option (Nat → Bool) := none) : CheckedProc :=
  (WordPropagation.analyze q inputs (stable? := stable?)).elim q (·.materialize inputs)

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
