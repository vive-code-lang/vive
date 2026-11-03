-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Optimize.Loops.Facts

namespace Vive.Core.Loops.Motion

inductive Operand where
  | entry (arg : Arg)
  | temp (index : Nat)
  deriving BEq, Repr, Inhabited

inductive Init where
  | binary (op : Bin) (left right : Operand)
  | zeros (side : BitEnd) (value : Operand)
  | select (cmp : Cmp) (left right yes no : Operand)
  | linear (base : Arg) (scale offset : UInt64)
  deriving Repr, Inhabited

/-- Scratch state is private. The checked destination is assigned only on
    reaching its original PC, so a side exit observes the original prefix. -/
structure Item where
  pc : Nat
  dst : Nat
  init : Init
  delta : UInt64
  deriving Repr, Inhabited

structure Plan where
  items : Array Item := #[]
  positions : Std.HashMap Nat Nat := {}
  deriving Inhabited

def Operand.eval (input : Arg → UInt64) (scratch : Array UInt64) : Operand → UInt64
  | .entry a => input a
  | .temp i => scratch[i]!

def Init.eval (input : Arg → UInt64) (scratch : Array UInt64) : Init → UInt64
  | .binary op x y => op.eval (x.eval input scratch) (y.eval input scratch)
  | .zeros side x => side.count (x.eval input scratch)
  | .select cmp a b yes no => (if cmp.eval (a.eval input scratch) (b.eval input scratch) then yes else no).eval input scratch
  | .linear base scale offset => scale * input base + offset

def Plan.initialize (p : Plan) (input : Arg → UInt64) :=
  p.items.foldl (fun s item => s.push (item.init.eval input s)) #[]

def Plan.at? (plan : Plan) (pc : Nat) : Option (Nat × Item) := do
  let i ← plan.positions[pc]?
  return (i,plan.items[i]!)

/-- A pure entry comparison can guard scratch initialization directly. For
    other control flow the lowerer executes the first original lap and starts
    cached execution only upon a backedge. -/
def entryBody? (p : CheckedProc) (region : Region) : Option Nat := do
  let .step (.cmp ..) yes no := p.code[region.header]! | none
  let taken := region.contains yes
  guard (taken != region.contains no)
  return if taken then yes else no

private def Plan.add (plan : Plan) (item : Item) : Plan :=
  ⟨plan.items.push item,plan.positions.insert item.pc plan.items.size⟩

private structure Context (p : CheckedProc) where
  region : Region
  facts : Facts p
  occupied : Nat

private def Context.entry? (c : Context p) (v : SSA.Value) : Option Arg := do
  let arg ← headerArg? p c.region v
  if let .reg i := arg then
    guard (c.occupied.testBit i)
  return arg

private def Context.invariant? (c : Context p) (v : SSA.Value) : Option Operand := do
  let available : Bool := match v with
    | .literal _ | .input _ => true
    | .result pc .. | .param pc _ =>
      !c.region.contains pc || c.facts.recurrences.any (fun r => r.value == v && r.step == 0)
    | _ => false
  guard available
  let arg ← c.entry? v
  return .entry arg

private structure Builder where
  values : Std.HashMap SSA.Value (Option Operand) := {}
  plan : Plan := {}
  deriving Inhabited

/-- Follow total word operations by SSA definition. A dependency declared
    later in source order is still initialized before its first scratch use. -/
private partial def materialize (c : Context p) (v : SSA.Value) : StateM Builder (Option Operand) := do
  if let some input := c.invariant? v then return some input
  if let some saved := (← get).values[v]? then return saved
  modify fun b => {b with values := b.values.insert v none}
  let .result pc dst true := v | return none
  unless c.region.contains pc do return none
  let .step op .. := p.graph.sites[pc]!.instruction | return none
  let read := fun (w : SSA.Word) => match w with
    | .literal n => pure (some (Operand.entry (.lit n)))
    | .use name => materialize c name
    | .load _ => pure none
  let expression : Option Init ← match op with
    | .bin f _ a b => do
      let some x ← read a | pure none
      let some y ← read b | pure none
      pure (some (Init.binary f x y))
    | .countZeros side _ a => do pure ((← read a).map (Init.zeros side))
    | .select cmp _ a b yes no => do
      let some x ← read a | pure none
      let some y ← read b | pure none
      let some t ← read yes | pure none
      let some f ← read no | pure none
      pure (some (Init.select cmp x y t f))
    | _ => pure none
  let some init := expression | return none
  let b ← get
  let temporary := Operand.temp b.plan.items.size
  set ({values := b.values.insert v (some temporary),plan := b.plan.add ⟨pc,dst,init,0⟩} : Builder)
  return some temporary

private def result? (site : SSA.Site) : Option SSA.Value := do
  let .step op .. := site.instruction | none
  let dst ← match op with
    | .bin _ d .. | .select _ d .. | .countZeros _ d .. => some d
    | _ => none
  let .value _ _ (some v@(.result ..)) _ := dst | none
  return v

/-- Hoist pure invariant word DAGs and replace scaled induction expressions
    by one initialization and a modular addition per completed lap. -/
def select (defs : Definitions p) (r : Region) (facts : Facts p) : Plan := Id.run do
  let c : Context p := ⟨r,facts,p.occupied[r.header]?.getD 0⟩
  let run : StateM Builder (Array SSA.Value) := do
    let mut scaled := #[]
    for pc in r.members do
      let site := p.graph.sites[pc]!
      if let some v := result? site then
        if (← materialize c v).isNone &&
            (site.instruction matches .step (.bin .mul ..) .. | .step (.bin .shl ..) ..) then
          scaled := scaled.push v
    return scaled
  let (scaled,b) := run.run {}
  if scaled.isEmpty then return b.plan
  let forms := defs.scalarForms r facts scaled
  let mut plan := b.plan
  for v in scaled do
    let .result pc dst true := v | continue
    let some f := forms[v]? | continue
    let some atom := f.atom | continue
    let some induction := facts.recurrences.find? (·.value == atom) | continue
    let some base := c.entry? atom | continue
    let delta := f.scale * ((induction.step % (UInt64.size : Int)).toNat).toUInt64
    plan := plan.add ⟨pc,dst,.linear base f.scale f.offset,delta⟩
  return plan

/-- Advancing a private scratch word and recomputing the source expression
    agree even when the counter or product wraps. -/
theorem advance_linear (base step scale offset : UInt64) :
    (scale*base+offset) + scale*step = scale*(base+step)+offset := by
  rw [UInt64.mul_add]
  ac_rfl

end Vive.Core.Loops.Motion
