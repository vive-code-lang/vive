-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Optimize.Loops.Lap
import Vive.Core.Optimize.Loops.Facts
import Vive.Core.SSA.WordFacts

/-! Some algorithms store bounded digits in full words. Use the range on
    a replacement record to propose a guard, never to assume a property
    of the old contents. A miss resumes at the original checked PC. -/
namespace Vive.Core.Loops.FieldRanges

open SSA.WordFacts

structure Probe where
  pc : Nat
  root : Nat
  high : UInt64
  fields : Std.HashSet Nat := {}
  deriving Inhabited

structure Plan where
  inputs : List Nat := []
  high : UInt64 := 0
  probes : Std.HashMap Nat Probe := {}
  cost : Nat := 0
  deriving Inhabited

private structure Domain where
  seeds : Cache := {}
  inputs : Std.HashSet Nat := {}
  probes : Std.HashMap SSA.Value Probe := {}
  projections : Std.HashMap Nat UInt64 := {}

/-- Only guard operands in arithmetic we can simplify. An unrelated large
    timestamp or identifier must not disable a narrow arithmetic path. -/
private def demanded (s : Spine p) : Std.HashSet SSA.Value := Id.run do
  let mut needed : Std.HashSet SSA.Value := {}
  for pc in s.pcs.reverse do
    let site := p.graph.sites[pc]!
    let pair ← match site.instruction with
      | .step (.cmp cmp a b) .. =>
        let some fit := noWrap? p cmp a b | continue
        pure (fit.left,fit.right)
      | .step (.bin _ dst a b) .. =>
        unless (dst.output? true).any needed.contains do continue
        pure (a,b)
      | _ => continue
    for w in [pair.1,pair.2] do
      if let .use v := w then needed := needed.insert v
  return needed

private def infer (c : Context) (spine : Spine p) : StateM Cache Domain := do
  let slots := p.decl.slots.toArray
  let mut widths : Std.HashMap Ty UInt64 := {}
  for pc in spine.pcs do
    let .step (.pack dst fields) .. := p.graph.sites[pc]!.instruction | continue
    let ty := slots[dst.home]!.ty
    unless ty matches .named .. do continue
    for f in fields do
      if slots[f.home]!.ty != .word then continue
      let some v := f.input? | continue
      let high := through (← wordFacts c (.use v)).high
      if high != UInt64.ofNat (UInt64.size-1) then
        widths := widths.insert ty (max (widths.getD ty 0) high)
  if widths.isEmpty then return {}
  let needed := demanded spine
  let mut d : Domain := {}
  for pc in spine.pcs do
    let site := p.graph.sites[pc]!
    for (v,_) in site.homes do
      unless needed.contains v do continue
      match v with
      | .param _ i =>
        if slots[i]!.ty != .word then continue
        unless d.seeds.contains v do d := {d with seeds := d.seeds.insert v (← wordFacts c (.use v))}
      | .input i =>
        if slots[i]!.ty == .word && p.graph.fixedInputs[i]! then
          d := {d with inputs := d.inputs.insert i}
      | _ => pure ()
    let .step (.scalar dst (.project src ⟨false,[i]⟩)) .. := site.instruction | continue
    unless slots[dst.home]!.ty == .word && (dst.output? true).any needed.contains do continue
    let some v := src.input? | continue
    let some high := widths[slots[src.home]!.ty]? | continue
    let probe := d.probes.getD v {pc,root := src.home,high}
    d := {d with probes := d.probes.insert v {probe with fields := probe.fields.insert i},
                 projections := d.projections.insert pc high}
  return d

private def ceiling (bits : Nat) := (2^bits-1 : Nat).toUInt64

/-- One forward walk. Only facts already established on this lap are
    available. In particular a width probe never constrains a backedge. -/
private def tests (d : Domain) (s : Spine p) (bits : Nat) : Std.HashSet Nat := Id.run do
  let mut facts := d.seeds
  for i in d.inputs do facts := facts.insert (.input i) (interval 0 (ceiling bits))
  let mut proved := {}
  for pc in s.pcs do
    let read := fun (w : SSA.Word) => match w.value? with
      | some (.literal n) => literal n
      | some v => facts.getD v {}
      | none => {}
    match p.graph.sites[pc]!.instruction with
    | .step (.scalar dst _) .. =>
      if let some high := d.projections[pc]? then
        if let some v := dst.output? true then facts := facts.insert v (interval 0 high)
    | .step (.bin op dst a b) .. =>
      if let some v := dst.output? true then facts := facts.insert v (binKnown op (read a) (read b))
    | .step (.cmp cmp a b) yes no =>
      if yes == no then continue
      if let some fit := noWrap? p cmp a b then
        if fit.admits (read fit.left) (read fit.right) then proved := proved.insert pc
      for w in [a,b] do
        if let .use v := w then facts := facts.insert v (onEdge p (.from pc .success) v (read w))
    | _ => pure ()
  return proved

/-- Use an ordered success path only. A refusing edge cannot bypass a
    probe and rejoin an unchecked computation. -/
private def checkedSpine? (p : CheckedProc) (r : Region) : Option (Spine p) := do
  guard (r.members.any (fun pc => p.code[pc]! matches .step (.pack ..) ..) &&
         r.members.any (fun pc => p.code[pc]! matches .step (.bin .mulHi ..) ..))
  let spine ← Spine.read? p r
  guard (spine.pcs.length + 2 == r.size)
  guard (spine.pcs.all fun pc => r.contains pc && match p.code[pc]! with
    | .step op yes no => !(op matches .call ..) && (!op.canTakeFailure || no == yes || !r.contains no)
    | _ => true)
  return spine

def select? (p : CheckedProc) (r : Region) (ctx : Thunk Context) (credited : Nat → Bool) :
    Option (Plan × Std.HashSet Nat) := do
  let spine ← checkedSpine? p r
  let d := (infer ctx.get spine).run' {}
  guard (!d.probes.isEmpty)
  let mut plan : Plan := {}
  for (_,probe) in d.probes do
    plan := {plan with probes := plan.probes.insert probe.pc probe, cost := plan.cost + probe.fields.size}
  -- Widen the invariant inputs as far as possible without losing savings.
  -- Each candidate is independently checked, including the chosen one.
  let score := fun (pcs : Std.HashSet Nat) => pcs.fold (init := 0) fun n pc => if credited pc then n else n+1
  let mut chosen := tests d spine 64
  unless d.inputs.isEmpty do
    let tight := tests d spine 1
    let goal := score tight
    if goal > plan.cost && goal > score chosen then
      let mut low := 1
      let mut high := 64
      chosen := tight
      while high-low > 1 do
        let mid := (low+high)/2
        let trial := tests d spine mid
        if score trial ≥ goal then
          low := mid
          chosen := trial
        else high := mid
      plan := {plan with inputs := d.inputs.toList,high := ceiling low}
  let fresh := chosen.filter (!credited ·)
  guard (fresh.size > plan.cost)
  return (plan,fresh)

end Vive.Core.Loops.FieldRanges
