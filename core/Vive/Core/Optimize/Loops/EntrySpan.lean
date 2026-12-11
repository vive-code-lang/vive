-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Optimize.Loops.Summary
import Vive.Core.Optimize.EffectPlan
import Vive.Core.Difference.Certificate
import Vive.Core.SSA.WordFacts

namespace Vive.Core.Loops.EntrySpan

/-- A word-sized remaining capacity is meaningful only after the source has
    established operand order. The subtraction may overwrite the old length's
    frame home. Its SSA definition still names the original length. -/
theorem exact_subtraction {length start count : UInt64} (ordered : start ≤ length)
    (fits : count ≤ length-start) : start.toNat + count.toNat ≤ length.toNat := by
  have h := UInt64.le_iff_toNat_le.mp fits
  rw [UInt64.toNat_sub_of_le length start ordered] at h
  have := UInt64.le_iff_toNat_le.mp ordered
  omega

/-- A fitting field at an exact displacement witnesses the preceding bytes. -/
theorem prefix_of_field {base offset extent : UInt64} {width bytes : Nat}
    (fits : base.toNat + offset.toNat < 2^64)
    (access : (base + offset).toNat + width ≤ extent.toNat)
    (covered : bytes ≤ offset.toNat + width) :
    base.toNat + bytes ≤ extent.toNat := by
  rw [UInt64.toNat_add,Nat.mod_eq_of_lt fits] at access
  omega

/-- Exact row strides may differ. Their greatest common divisor bounds the
    distance between any two distinct starts, even if an input aliases another. -/
theorem stride_separation {a b s t : UInt64} {bytes : Nat}
    (left : a.toNat * s.toNat < 2^64) (right : b.toNat * t.toNat < 2^64)
    (width : bytes ≤ Nat.gcd s.toNat t.toNat) :
    let x := (a * s).toNat
    let y := (b * t).toNat
    x = y ∨ x + bytes ≤ y ∨ y + bytes ≤ x := by
  dsimp only
  rw [UInt64.toNat_mul,UInt64.toNat_mul,Nat.mod_eq_of_lt left,Nat.mod_eq_of_lt right]
  let g := Nat.gcd s.toNat t.toNat
  have multiples {n step : Nat} (h : g ∣ step) : g ∣ n * step := Nat.dvd_mul_left_of_dvd h n
  obtain ⟨i,hi⟩ := multiples (n := a.toNat) (Nat.gcd_dvd_left s.toNat t.toNat)
  obtain ⟨j,hj⟩ := multiples (n := b.toNat) (Nat.gcd_dvd_right s.toNat t.toNat)
  rw [hi,hj]
  have apart {u v : Nat} (h : u < v) : g*u + bytes ≤ g*v := by
    exact Nat.le_trans (Nat.add_le_add_left width _) (by
      simpa only [Nat.mul_succ] using Nat.mul_le_mul_left g (Nat.succ_le_of_lt h))
  rcases Nat.lt_trichotomy i j with h | h | h
  · exact .inr (.inl (apart h))
  · exact .inl (by rw [h])
  · exact .inr (.inr (apart h))

theorem field_in_window {first count stride phase width extent lap : Nat}
    (preflight : first + count*stride ≤ extent) (member : lap < count)
    (field : phase + width ≤ stride) :
    first + lap*stride + phase + width ≤ extent := by
  have bound := Nat.mul_le_mul_right stride (Nat.succ_le_of_lt member)
  rw [Nat.succ_mul] at bound
  omega

theorem word_field_in_window {first count stride phase extent lap : UInt64} {width : Nat}
    (preflight : first.toNat + count.toNat*stride.toNat ≤ extent.toNat)
    (member : lap.toNat < count.toNat) (field : phase.toNat + width ≤ stride.toNat) :
    (first + lap*stride + phase).toNat + width ≤ extent.toNat := by
  have fit := field_in_window preflight member field
  have lim := extent.toNat_lt
  have product : lap.toNat*stride.toNat < 2^64 := by omega
  have base : first.toNat + lap.toNat*stride.toNat < 2^64 := by omega
  have offset : first.toNat + lap.toNat*stride.toNat + phase.toNat < 2^64 := by omega
  simpa only [UInt64.toNat_add,UInt64.toNat_mul,Nat.mod_eq_of_lt product,
    Nat.mod_eq_of_lt base,Nat.mod_eq_of_lt offset] using fit

theorem divided_window {first room count stride extent : Nat}
    (preflight : first + room ≤ extent) (fits : count ≤ room / stride) :
    first + count*stride ≤ extent := by
  have bound := Nat.le_trans (Nat.mul_le_mul_right stride fits) (Nat.div_mul_le_self room stride)
  omega

private inductive Goal where
  | order (lo hi : SSA.Value)
  | window (view : Nat) (base count scale : SSA.Value)
  deriving BEq, Hashable, Inhabited

private def Goal.map (f : SSA.Value → SSA.Value) : Goal → Goal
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

structure Edges where
  predecessors : Array (List SSA.Edge)
  effects : EffectCursor

structure Context (p : CheckedProc) where
  edges : Thunk Edges
  gaps : GapPlan.Plan p
  ranges : Thunk SSA.WordFacts.Context

private def index (table : SlotTable p) (effects : EffectPlan) : Edges := Id.run do
  let mut preds := Array.replicate p.code.size []
  let live := (p.graph.flow.get.toOption.map (·.live)).getD #[]
  preds := preds.modify 0 (.entry :: ·)
  for h : pc in [:p.code.size] do
    unless live[pc]?.getD false do continue
    for (dst,kind) in SSA.successors p.code[pc] do
      preds := preds.modify dst (.from pc kind :: ·)
  return ⟨preds,effects.atProc p table⟩

def prepare (p : CheckedProc) (effects : EffectPlan) (gaps : GapPlan.Plan p := {})
    (table : Thunk (SlotTable p) := Thunk.mk fun _ => p.slotTable) : Context p :=
  ⟨Thunk.mk fun _ => index table.get effects,gaps,Thunk.mk fun _ => SSA.WordFacts.contextOf p #[]⟩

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
    if let some old := (← get).answers[(pc,g)]? then return old
    let m ← get
    if m.remaining == 0 then return false
    -- A cyclic premise supplies no proof. Independent incoming edges must
    -- each supply a finite derivation of the same requested fact.
    set {m with answers := m.answers.insert (pc,g) false, remaining := m.remaining-1}
    let incoming := c.edges.get.predecessors[pc]!
    let known ← if incoming.isEmpty then pure false else incoming.allM fun e => onEdge c pc e g
    modify fun m => {m with answers := m.answers.insert (pc,g) known}
    return known

  private partial def onEdge (c : Context p) (dst : Nat) (edge : SSA.Edge) (goal : Goal) : StateM Memo Bool := do
    let args := p.graph.edgeArguments edge
    let g := goal.map fun v => match v with
      | .param pc _ => if pc == dst then (args.lookup v).getD v else v
      | _ => v
    if g.mentions .vacant then return false
    if g.closed then return true
    let .from pc kind := edge | return false
    if let .window view .. := g then
      unless (c.edges.get.effects.onEdge p.code[pc]! kind).stableExtent view do return false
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
  if memo.answers.isEmpty then return (#[], fun _ => out)
  if c.gaps.additional.isNone then return (#[], fun _ => out)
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
