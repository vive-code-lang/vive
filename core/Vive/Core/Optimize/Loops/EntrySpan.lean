-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Optimize.Loops.Summary
import Vive.Core.Optimize.ByteMoveRuns
import Vive.Core.Optimize.EffectPlan
import Vive.Core.Difference.Certificate
import Vive.Core.SSA.WordFacts

namespace Vive.Core.Loops.EntrySpan

private inductive Goal where
  | order (lo hi : SSA.Value)
  | window (view : Nat) (base count scale : SSA.Value)
  deriving BEq, Hashable, Inhabited

@[inline] private def Goal.map (f : SSA.Value → SSA.Value) : Goal → Goal
  | .order a b => .order (f a) (f b)
  | .window v a b scale => .window v (f a) (f b) (f scale)

private def Goal.mentions (g : Goal) (v : SSA.Value) := match g with
  | .order a b => a == v || b == v
  | .window _ a b scale => a == v || b == v || scale == v

private def Goal.closed : Goal → Bool
  | .order (.literal a) (.literal b) => a ≤ b
  | .order a b => a == b || a == .literal 0 || b == .literal (-1)
  | .window _ (.literal 0) (.literal 0) _ => true
  | _ => false

/-- An immediate entry check may need an edge's effects without
    walking back through the worker's predecessors. -/
structure Context (p : CheckedProc) where
  private predecessors : Thunk (Array (List SSA.Edge))
  private effects : Thunk EffectCursor
  gaps : GapPlan.Plan p
  ranges : Thunk SSA.WordFacts.Context

private def index (p : CheckedProc) : Array (List SSA.Edge) :=
  let live := (p.graph.flow.get.toOption.map (·.live)).getD #[]
  let roots : Array (List SSA.Edge) := (Array.replicate p.code.size []).modify 0 (.entry :: ·)
  ProcFlow.foldLive p.code live roots fun rows ins pc =>
    (SSA.successors ins).foldl (fun preds (dst,kind) => preds.modify dst (.from pc kind :: ·)) rows

def prepare (p : CheckedProc) (effects : EffectPlan) (gaps : GapPlan.Plan p := {})
    (table : Thunk (SlotTable p) := Thunk.mk fun _ => p.slotTable) : Context p :=
  { predecessors := Thunk.mk fun _ => index p
    effects := Thunk.mk fun _ => effects.atProc p table.get
    ranges := Thunk.mk fun _ => SSA.WordFacts.contextOf p #[]
    gaps }

/-- A unique predecessor may forward a comparison through several
    blocks. A definition in the block starts a fresh dynamic value. -/
private def edgeUpper? (p : CheckedProc) (incoming : Thunk (Array (List SSA.Edge))) (v : SSA.Value) :
    Nat → SSA.Edge → Option Nat
  | 0,_ | _,.entry => none
  | k+1,e@(.from pc _) => do
    let high := (SSA.WordFacts.onEdge p e v {}).high
    if high != -1 then return high.toNat
    let head := p.graph.heads[pc]!
    if head == 0 then none
    match v with
    | .param i _ | .result i .. => if p.graph.heads[i]! == head then none
    | _ => pure ()
    let [from_] := incoming.get[head]! | none
    edgeUpper? p incoming v k from_

/-- Bound a lane preheader on every outside edge. The scalar
    backedges bypass it and cannot constrain the incoming value. -/
def upperOnEntry? (c : Context p) (info : Info p) : Nat → Arg → Option Nat :=
  let incoming := c.predecessors
  fun header arg => match arg with
  | .lit n => some n.toNat
  | .reg slot => do
    let region ← info.atHeader? header
    let v ← p.graph.valueAt? header slot
    let mut bound := 0
    for start in region.entries do
      bound := max bound (← edgeUpper? p incoming v p.code.size start.edge)
    return bound

private def differenceValue (p : CheckedProc) (pc : Nat) (v : SSA.Value) :
    Option Vive.Analysis.Difference.Value := do
  if v == .literal 0 then return .zero
  let i ← v.home?
  guard (p.graph.valueAt? pc i == some v)
  return .word i

private def demand? (p : CheckedProc) (pc : Nat) : Goal → Option GapPlan.Demand
  | .order a b => do return ⟨pc, ← differenceValue p pc b, ← differenceValue p pc a, 0⟩
  | .window v a (.literal n) (.literal scale) => do
    return ⟨pc,.extent v, ← differenceValue p pc a, n.toNat*scale.toNat⟩
  | _ => none

private structure Memo where
  answers : Std.HashMap (Nat × Goal) Bool := {}
  remaining : Nat := 0
  words : SSA.WordFacts.Cache := {}

private def upper (c : Context p) (pc : Nat) (w : SSA.Word) : StateM Memo Nat := do
  let (fact,words) := (SSA.WordFacts.factsAt c.ranges.get pc w).run (← get).words
  modify fun m => {m with words}
  return fact.high.toNat

/-- Peel one literal operand from a commutative word operation. -/
private def literalSide? (p : CheckedProc) (result : SSA.Value) :
    Option (Bin × Nat × SSA.Word × Nat) := do
  let .result pc _ true := result | none
  let .step (.bin f _ x y) .. := p.graph.sites[pc]!.instruction | none
  guard (f matches .add | .mul)
  if let some (.literal k) := y.value? then return (f,pc,x,k.toNat)
  let some (.literal k) := x.value? | none
  return (f,pc,y,k.toNat)

private def fieldCovers (c : Context p) (base count scale : SSA.Value)
    (index : SSA.Word) (width : Nat) : StateM Memo Bool := do
  let .literal n := count | return false
  let .literal k := scale | return false
  let some pos := index.value? | return false
  let bytes := n.toNat * k.toNat
  if pos == base then return bytes ≤ width
  let some (.add,pc,x,phase) := literalSide? p pos | return false
  if x.value? != some base || bytes > phase + width then return false
  return (← upper c pc x) + phase < UInt64.size

/-- Any two exact multiples are equal or at least one unit apart. -/
private def multiple (c : Context p) (v : SSA.Value) : StateM Memo Nat := do
  if let .literal n := v then return n.toNat
  let some (.mul,pc,x,step) := literalSide? p v | return 1
  return if (← upper c pc x) * step < UInt64.size then step else 1

/-- An SSA comparison contributes order on its taken edge. Use a stronger
    endpoint to answer a demand, or keep walking the original demand. -/
private def strengthened (g : Goal) (lo hi : SSA.Value) : List Goal :=
  if lo == hi then [] else match g with
  | .order a b =>
    (if a == lo then [.order hi b] else []) ++ (if b == hi then [.order a lo] else [])
  | .window v base count scale =>
    (if count == lo then [.window v base hi scale] else []) ++
    (if base == lo then [.window v hi count scale] else [])

mutual
  private partial def before (c : Context p) (pc : Nat) (g : Goal) : StateM Memo Bool := do
    if g.mentions .vacant then return false
    if g.closed || (demand? p pc g).any c.gaps.proves then return true
    let key := (pc,g)
    -- Reserve an unseen goal as false so a cycle cannot prove itself.
    -- A repeated query spends no work and can reuse a completed proof.
    let prior ← modifyGet fun (m : Memo) =>
      if m.remaining == 0 then (some (m.answers.getD key false),m)
      else
        let (old,answers) := m.answers.getThenInsertIfNew? key false
        (old,{m with answers, remaining := if old.isSome then m.remaining else m.remaining - 1})
    if let some old := prior then return old
    let incoming := c.predecessors.get[pc]!
    let known ← if incoming.isEmpty then pure false else incoming.allM fun e => onEdge c pc e g
    if known then modify fun m => {m with answers := m.answers.insert key true}
    return known

  private partial def onEdge (c : Context p) (dst : Nat) (edge : SSA.Edge) (goal : Goal) : StateM Memo Bool := do
    let g := goal.map fun v => match v with
      | .param pc _ => if pc == dst then (p.graph.edgeArgument? edge v).getD v else v
      | _ => v
    if g.mentions .vacant then return false
    if g.closed then return true
    let .from pc kind := edge | return false
    if let .window view .. := g then
      unless (c.effects.get.onEdge p.code[pc]! kind).stableExtent view do return false
    if let .step op .. := p.graph.sites[pc]!.instruction then
      if let .cmp cmp left right := op then
        if let some a := left.value? then
          if let some b := right.value? then
            let rel := cmp.edge (kind == .success)
            let stronger := (if rel.impliesLE then strengthened g a b else []) ++
              (if rel.flip.impliesLE then strengthened g b a else [])
            if ← stronger.anyM fun sub => before c pc sub then return true
      if kind == .success then
        if let .order (.literal 1) step := g then
          if let .divmod _ _ _ divisor := op then
            if divisor.value? == some step then return true
        if let .window view base count scale := g then
          match op with
          | .byteLoad _ v i layout | .byteStore v i _ layout =>
            if v.home == view && (← fieldCovers c base count scale i layout.bytes) then return true
          | .len d v =>
            if count == .result pc d.home true && v.home == view && scale == .literal 1 && base == .literal 0 then
              return true
          | .bin .sub d high low =>
            if count == .result pc d.home true && scale == .literal 1 && low.value? == some base then
              if let some hi := high.value? then
                return (← before c pc (.order base hi)) && (← before c pc (.window view (.literal 0) hi (.literal 1)))
          | .divmod quotient _ raw divisor =>
            if count == .result pc quotient.home true && divisor.value? == some scale then
              if let some amount := raw.value? then return ← before c pc (.window view base amount (.literal 1))
          | _ => pure ()
    if kind != .preflight && p.graph.sites[pc]!.results.any (fun v =>
        match v with | .result _ _ ok => ok == (kind == .success) && g.mentions v | _ => false) then
      return false
    before c pc g
end

private def entryValue? (p : CheckedProc) (r : Region) : Arg → Option SSA.Value
  | .lit n => some (.literal n)
  | .reg home => p.graph.valueAt? r.header home

/-- Project a finite positive-stride field to the capacity demanded at the
    original external entry. No speculative guard is introduced. -/
private def obligation (p : CheckedProc) (r : Region) (t : Trip) (s : Span) : Option Goal := do
  guard (!t.postTest && t.phase == 0 && 0 ≤ s.offset)
  -- The admitting comparison bounds this lap's element index even if its
  -- recurrence jumps over the stop or wraps on a subsequent lap.
  if t.relation == .less && s.base == .reg t.counter && s.scale > 0 &&
      s.offset.toNat + s.width ≤ s.scale.toNat then
    guard (s.scale.toNat < UInt64.size)
    return .window s.view (.literal 0) (← entryValue? p r t.limit) (.literal s.scale.toNat.toUInt64)
  guard (s.scale == 1 && s.step > 0 && s.offset.toNat + s.width ≤ s.step.toNat)
  let base ← entryValue? p r s.base
  let count ← if t.step == -1 && t.limit == .lit 0 &&
      (t.relation == .different || t.relation == .greater) then entryValue? p r (.reg t.counter)
    else if t.step == 1 && t.relation == .less then entryValue? p r t.limit else none
  guard (s.step.toNat < UInt64.size)
  return .window s.view base count (.literal s.step.toNat.toUInt64)

private def initial (p : CheckedProc) : Memo := {remaining := 8 * min 512 (p.code.size+1)}

private def moveBase? (p : CheckedProc) (n pos : SSA.Value) : Option SSA.Value := do
  let .result pc _ true := pos | none
  let .step (.bin .add _ x y) .. := p.graph.sites[pc]!.instruction | none
  if y.value? == some n then x.value? else if x.value? == some n then y.value? else none

/-- A move with matching order already handles the entire fitted span.
    For descending end cursors, compare the starts if both added the
    length. A wrapped end is below the length and fails the native guard. -/
def directedMove (c : Context p) (r : Region) (m : ByteMoveRuns.Scan) : Bool := Id.run do
  let get := p.graph.valueAt? r.header
  let some read := get m.src | return false
  let some write := get m.dst | return false
  let some count := get m.left | return false
  let query : StateM Memo Bool := r.entries.allM fun e =>
    let cursor := e.bind id
    let x := cursor read
    let y := cursor write
    let goal := match m.direction with
      | .forward => Goal.order y x
      | .backward =>
        let start := moveBase? p (cursor count)
        match start x, start y with
        | some src, some dst => Goal.order src dst
        | _,_ => Goal.order x y
    onEdge c r.header e.edge goal
  return query.run' (initial p)

/-- On every entry, all rows must fit and the counter must start at zero.
    Each input must coincide with the output or be disjoint from it. -/
def coversRows (c : Context p) (r : Region) (counter view : Nat)
    (dst : Arg) (inputs : List Arg) (bytes : Nat) : Bool := Id.run do
  let some first := entryValue? p r (.reg counter) | return false
  let some x := entryValue? p r dst | return false
  let some ys := inputs.mapM (entryValue? p r) | return false
  if r.entries.isEmpty || bytes ≥ UInt64.size then return false
  let proof : StateM Memo Bool := do
    let others := ys.filter (· != x)
    unless others.isEmpty do
      let a ← multiple c x
      for y in others do
        if Nat.gcd a (← multiple c y) < bytes then return false
    let fits := fun v => Goal.window view v (.literal bytes.toUInt64) (.literal 1)
    r.entries.allM fun edge => do
      unless ← onEdge c r.header edge.edge (.order first (.literal 0)) do return false
      (x :: others).allM fun v => onEdge c r.header edge.edge (fits v)
  return proof.run' (initial p)

/-- A complete-cell window covers an active access at the product of
    its index and stride when the stride also holds the entire field. -/
def coversProduct (context : Context p) (r : Region) (view width : Nat) (limit stride : Arg) : Bool := Id.run do
  if r.entries.isEmpty || width ≥ UInt64.size then return false
  let some count := entryValue? p r limit | return false
  let some step := entryValue? p r stride | return false
  let query : StateM Memo Bool := r.entries.allM fun edge => do
    return (← onEdge context r.header edge.edge (.window view (.literal 0) count step)) &&
      (← onEdge context r.header edge.edge (.order (.literal width.toUInt64) step))
  return (query.run (initial p)).1

private def survey (c : Context p) (r : Region) (f : Facts p) (already : Nat → Bool) :
    Array GapPlan.Demand × (GapPlan.Plan p → Array Nat) := Id.run do
  let some trip := f.trip | return (#[], fun _ => #[])
  if trip.postTest || !f.guards.isEmpty || r.entries.isEmpty then return (#[], fun _ => #[])
  let action := fun (c : Context p) => show StateM Memo (Array Nat) from do
    let mut out := #[]
    for s in f.accesses do
      if already s.pc then continue
      let some g := obligation p r trip s | continue
      unless f.effects.get.stableExtent s.view do continue
      let known ← r.entries.allM fun e => onEdge c r.header e.edge g
      if known then out := out.push s.pc
    return out
  let start := initial p
  -- Discover predecessor queries using only the facts already in hand.
  let preliminary := if c.gaps.additional.isNone then c else {c with gaps := {c.gaps with additional := none}}
  let (out,memo) := (action preliminary).run start
  if memo.answers.isEmpty || c.gaps.additional.isNone then return (#[], fun _ => out)
  let uses := memo.answers.toArray.filterMap fun ((pc,g),_) => demand? p pc g
  let exhausted := memo.remaining == 0
  return (uses, fun gaps =>
    -- Exhaustion can leave a query outside the memo. Replay also covers new paths.
    if !exhausted && !uses.any gaps.proves then out
    else (action {c with gaps}).run' start)

/-- Share predecessor queries across the procedure while each walk keeps
    its own entry obligations, cycle detection and remaining work. -/
def covered (context : Context p)
    (regions : Array (Region × Facts p)) (already : Nat → Bool) : Std.HashSet Nat := Id.run do
  if regions.isEmpty then return {}
  let walks := regions.map fun (r,f) => survey context r f already
  let mut answers := context.gaps.atSites (walks.flatMap Prod.fst)
  let mut found : Std.HashSet Nat := {}
  for (r,f) in regions, (_,finish) in walks do
    -- An enclosing region can discharge an access that would otherwise
    -- consume this walk's budget. Revisit only the overlapping walk.
    let mut resume := finish
    if !found.isEmpty && f.accesses.any (fun s => found.contains s.pc) then
      let (uses,next) := survey context r f (fun pc => already pc || found.contains pc)
      answers := answers.atSites uses
      resume := next
    for pc in resume answers do found := found.insert pc
  return found

end Vive.Core.Loops.EntrySpan
