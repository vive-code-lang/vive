-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.DeferredIndex
import Vive.Core.Optimize.Loops.Query
import Vive.Core.Optimize.Loops.Facts
import Vive.Core.SSA.WordFacts.Context
import Vive.Core.Optimize.Loops.Ordered.Guards

namespace Vive.Core.Loops.Arithmetic

/-- A mathematical upper bound `scale * parameter + bias`. A wrapping
    unsigned sum or product is at most its mathematical value. Coefficients
    never wrap, and we stop composing when they outgrow the word domain. -/
private structure Upper where
  parameter : Option SSA.Value := none
  scale : Nat := 0
  bias : Nat := 0
  deriving Inhabited

private def Upper.combine (op : Bin) (a b : Upper) : Option Upper := do
  let parameter := a.parameter <|> b.parameter
  if a.parameter.isSome && b.parameter.isSome then
    guard (a.parameter == b.parameter)
  let (scale,bias) ← match op with
    | .add | .bor | .xor => some (a.scale+b.scale,a.bias+b.bias)
    | .mul => do
      guard (a.scale == 0 || b.scale == 0)
      some (a.scale*b.bias + b.scale*a.bias,a.bias*b.bias)
    | _ => none
  guard (scale ≤ wordMax && bias ≤ wordMax)
  return ⟨parameter,scale,bias⟩

-- Each projected instruction defines one upper bound.
private abbrev Memo := Query.Cache Nat Upper

@[inline] private def read : SSA.Word → Query.Ask Memo Upper
  | .literal n => pure (some {bias := n.toNat})
  | .load _ => pure none
  | .use v => Query.read v

private def upper (p : CheckedProc) (r : Region) :
    Query.Lookup Memo Upper := fun v => do
  if let .literal n := v then return .answer (some {bias := n.toNat})
  if let .param pc _ := v then
    return .answer (if pc == r.header then some ⟨some v,1,0⟩ else none)
  let .result pc _ true := v | return .answer none
  unless r.contains pc do return .answer none
  Query.memo pc do
    match p.graph.sites[pc]!.instruction with
    | .step (.byteLoad _ _ _ l) .. | .step (.octetLoad _ _ _ l) .. =>
      return some {bias := l.maxValue.toNat}
    | .step (.scalar _ (.wordOfOctet _)) .. => return some {bias := 255}
    | .step (.set _ a) .. => read a
    | .step (.bin .band _ _ (.literal n)) .. | .step (.bin .band _ (.literal n) _) .. =>
      return some {bias := n.toNat}
    | .step (.bin .shr _ _ (.literal n)) .. =>
      return some {bias := wordMax >>> (n.toNat % 64)}
    | .step (.bin .shl _ a (.literal n)) .. =>
      let some x ← read a | return none
      return x.combine .mul {bias := 1 <<< (n.toNat % 64)}
    | .step (.bin op _ a b) .. =>
      let some x ← read a | return none
      let some y ← read b | return none
      return x.combine op y
    | _ => return none

private def project (p : CheckedProc) (r : Region) (w : SSA.Word) : StateM Memo (Option Upper) :=
  let save := fun (v : SSA.Value) x (s : Memo) =>
    if let .result pc .. := v then Query.save pc x s else s
  Query.run (upper p r) save (read w .answer)

private structure Growth where
  seed : Nat := 0
  scale : Nat := 0
  bias : Nat := 0

/-- Every external entry supplies a seed. Join all backedges by taking
    the componentwise maximum of their nonnegative transfer functions. -/
private def growth (p : CheckedProc) (r : Region) (v : SSA.Value) :
    StateM Memo (Option Growth) := do
  let some param := p.graph.parameter? v | return none
  let mut g : Growth := {}
  for (edge,src) in param.incoming do
    if let .from pc _ := edge then
      if r.contains pc then
        let some u ← project p r (.use src) | return none
        if u.parameter.any (· != v) then return none
        g := {g with scale := max g.scale u.scale, bias := max g.bias u.bias}
        continue
    let .literal seed := src | return none
    g := {g with seed := max g.seed seed.toNat}
  return some g

/-- How many visits have input at most `bound`? Solve additive growth
    directly. A growing multiplicative recurrence doubles after its first
    nonzero value, so it takes at most a word's worth of iterations. -/
private def Growth.visits (g : Growth) (bound : Nat) : Nat := Id.run do
  if g.seed > bound then return 0
  if g.scale == 0 then return if g.bias ≤ bound then wordMax else 1
  if g.scale*g.seed + g.bias ≤ g.seed then return wordMax
  if g.scale == 1 then return (bound-g.seed)/g.bias+1
  let mut x := g.seed
  let mut visits := 0
  while x ≤ bound do
    visits := visits + 1
    x := x*g.scale + g.bias
  return visits

open Optimizer.Elision.Stream (Fitted)

/-- Recover a constant factor applied to a slot during this lap. Before
    entry, the stored product itself is already an invariant. -/
private def factor (p : CheckedProc) (r : Region) (v : SSA.Value) : SSA.Value × Int := Id.run do
  let .result pc _ true := v | return (v,1)
  unless r.contains pc do return (v,1)
  match p.graph.sites[pc]!.instruction with
  | .step (.bin .mul _ (.literal k) (.use w)) ..
  | .step (.bin .mul _ (.use w) (.literal k)) .. => return (w,Linear.signed k)
  | .step (.bin .shl _ (.use w) (.literal k)) .. => return (w,Linear.signed ((1 : UInt64) <<< (k % 64)))
  | _ => return (v,1)

private def index? (p : CheckedProc) (r : Region) (pc : Nat) (a : Optimizer.Access) :
    Option (SSA.Value × Int) := do
  let .reg slot := a.index | none
  return factor p r (← p.graph.valueAt? pc slot)

/-- Every fitted span can bound the word it scales. Keep the largest
    available factor for each word, regardless of how the span was found. -/
private def sources (p : CheckedProc) (r : Region) (spans : Array Span) :
    Std.HashMap SSA.Value Fitted := Id.run do
  let mut units : Std.HashMap SSA.Value Fitted := {}
  for s in spans, i in [:spans.size] do
    unless s.offset == 0 && s.step > 0 && s.scale ≥ 0 do continue
    let some (sum,k) := (Optimizer.Access.atInstr p.code[s.pc]!).bind (index? p r s.pc) | continue
    let unit := k.toNat
    if unit > 0 && !units[sum]?.any (fun u => unit ≤ u.unit) then
      units := units.insert sum ⟨i,unit,.high⟩
  return units

/-- Propose the operands that need their own equations. The stream
    checker reads the physical slots again at the corresponding site. -/
private def fitted? (p : CheckedProc) (r : Region) (units : Std.HashMap SSA.Value Fitted)
    (pc : Nat) (left : SSA.Word) (test : SSA.WordFacts.Fits) : Option (Nat × Fitted) := do
  match test.op, test.left, test.right with
  | .add, _, _ =>
    let src ← units[test.result]?
    let .use v := left | none
    let lap := match (factor p r v).1 with | .param site _ => site == r.header | _ => false
    return (pc,{src with kind := if lap then .aboveLap else .aboveBase})
  | .mul, .use v, .literal k | .mul, .literal k, .use v =>
    let .result producer _ true := test.result | none
    let src ← units[v]?
    guard (k.toNat ≤ src.unit)
    return (producer,src)
  | _, _, _ => none

/-- Use fitted addresses before asking for a bound on a recurrence. -/
def select (defs : Definitions p) (r : Region) (spans : Array Span) : Plan := Id.run do
  let units := deferredIndex fun _ => sources p r spans
  let mut out : Plan := {}
  let mut memo : Memo := {}
  let mut growths : Std.HashMap SSA.Value (Option Growth) := {}
  for pc in r.members do
    if pc == r.header then continue
    let .step (.cmp cmp a b) yes _ := p.graph.sites[pc]!.instruction | continue
    -- Bulk validates each crossed test even when a scalar decision already fixes its edge.
    if let (.le,.use v,.literal n) := (cmp,a,b) then
      if let some src := units.get[v]? then
        if wordMax / src.unit ≤ n.toNat then
          out := {out with facts := out.facts.insert pc {src with kind := .scaled}}
          continue
    if defs.decisions.contains pc then continue
    let (op,left,right) ← match cmp,b with
      | .le,.literal n =>
        let .step (.bin .add _ x y) .. := p.graph.sites[yes]!.instruction | continue
        let k := SSA.Word.literal (wordMax - n.toNat).toUInt64
        unless (x == a && y == k) || (y == a && x == k) do continue
        pure (IR.Bin.add,x,y)
      | _,_ =>
        let some test := SSA.WordFacts.noWrap? p cmp a b | continue
        if let some (site,q) := fitted? p r units.get pc a test then
          out := {out with facts := out.facts.insert site q}
          continue
        pure (test.op,test.left,test.right)
    let (x,m) := (project p r left).run memo
    let (y,m) := (project p r right).run m
    memo := m
    let some x := x | continue
    let some y := y | continue
    let some u := x.combine op y | continue
    let some v := u.parameter | continue
    if !growths.contains v then
      let (g,m) := (growth p r v).run memo
      growths := growths.insert v g
      memo := m
    let some g := growths[v]?.join | continue
    let laps := if u.scale == 0 then wordMax else g.visits ((wordMax-u.bias)/u.scale)
    if laps > 1 then
      out := {out with tests := out.tests.insert pc, maxLaps := min out.maxLaps laps}
  return out

private def translatedBase? (p : CheckedProc) (r : Region) (counter : SSA.Value) (i b : SSA.Word) :
    Option (Arg × Int × Int) := do
  let .use cursor := i | none
  let (index,step) := factor p r cursor
  guard (index == counter)
  let .use start := b | none
  let (base,scale) := factor p r start
  match base with
  | .param pc _ | .result pc .. => guard (!r.contains pc)
  | .input _ => pure ()
  | _ => none
  return (← headerArg? p r base,scale,step)

private def unscaled (s : Span) := s.scale == 1 && s.step == 1

private def translatedAt? (p : CheckedProc) (r : Region) (counter : SSA.Value) (pc : Nat)
    (a : Optimizer.Access) : Option Span := do
  let (sum,unit) ← index? p r pc a
  let .result defPC _ true := sum | none
  let .step (.bin .add _ x y) .. := p.graph.sites[defPC]!.instruction | none
  let (base,scale,step) ← translatedBase? p r counter x y <|> translatedBase? p r counter y x
  guard (unit > 0 && scale > 0 && step > 0)
  let s : Span := ⟨pc,a.owner,a.width,base,scale*unit,0,step*unit⟩
  guard (s.scale < (UInt64.size : Int) && (unscaled s || s.step == (a.width : Int)))
  return s

/-- Recover `(base * scale + lap * step) * unit` for a zero-based cursor. -/
def translated (p : CheckedProc) (r : Region) (f : Facts p) (t : Trip) :
    Array Span := Id.run do
  unless t.UnitAscent do return #[]
  let some recu := f.recurrences.find? (·.home == t.counter) | return #[]
  unless recu.initial.all (·.2 == .literal 0) do return #[]
  -- Version scaled streams together. A remaining indexed refusal in the
  -- hot lap can prevent native vectorization of the longer version.
  let (out,complete) := f.foldAccesses ((#[] : Array Span), true) fun (out,complete) pc a known =>
    if known then (out,complete) else match translatedAt? p r recu.value pc a with
    | some hit => (out.push hit,complete)
    | none => (out,false)
  if complete then return out
  return out.filter unscaled
end Vive.Core.Loops.Arithmetic
