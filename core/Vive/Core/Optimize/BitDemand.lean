-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Optimize.BitDemand.Masks
import Vive.Core.SSA.WordFacts

/-! Propagate demands back through SSA values and project the result
    onto the checked procedure's comparison and load sites. -/
namespace Vive.Core.BitDemand
open SSA.WordFacts

structure Demand where
  masks : Std.HashMap SSA.Value Mask := {}
  pending : List SSA.Value := []

def Demand.add (d : Demand) (v : SSA.Value) (need : Mask) : Demand := Id.run do
  unless v matches .result .. | .param .. | .input .. do return d
  let old := d.masks.getD v 0
  let more := need ||| old
  if more == old then return d
  return ⟨d.masks.insert v more,if v matches .input .. then d.pending else v :: d.pending⟩

def Demand.word (d : Demand) (w : SSA.Word) (need : Mask) : Demand :=
  match w with | .use v => d.add v need | _ => d

def Demand.input (d : Demand) (b : SSA.Binding) (need : Mask) : Demand :=
  match b with | .value _ (some v) .. => d.add v need | _ => d

def Demand.observe (d : Demand) (op : Operation SSA.Binding SSA.Word) : Demand :=
  op.foldOperands d (fun s role b => match role,b with
    | .write,_ | .clear,_ => s
    | _,.value _ (some v) .. => s.add v all
    | _,_ => s) (fun s w => s.word w all)

abbrev Inputs := Std.HashMap String (Array Mask)
abbrev Exits := Bool → Nat → Mask

def seed (p : CheckedProc) (inputs : Inputs) (exitMask : Exits) : Demand := Id.run do
  let mut d := {}
  let slots := p.decl.slots.toArray
  for site in p.graph.sites do
    if let .ret ok := site.instruction then
      for result in site.returns do d := d.add result.value (exitMask ok result.home)
    let .step op .. := site.instruction | continue
    match op with
    | .scalar (.value ..) (.project _ ⟨true,[]⟩) => pure ()
    | .borrow _ src ⟨false,[]⟩ =>
      if slots[src.home]!.ty != .word then d := d.observe op
    | .drop b => if slots[b.home]!.ty != .ref .word then d := d.observe op
    | .set (.value ..) _ | .bin _ (.value ..) .. | .select _ (.value ..) .. => pure ()
    | .byteLoad (.value ..) _ idx _ | .octetLoad (.value ..) _ idx _ => d := d.word idx all
    | .call name [] args [] =>
      if let some needs := inputs[name]? then
        for (b,i) in args.zipIdx do
          if let .value _ (some v) .. := b then d := d.add v needs[i]!
      else d := d.observe op
    | _ => d := d.observe op
  return d

/-- Only SSA uses receive masks. When a join can lie on a cycle, keep
    the query order because the first visit seeds the cycle's cached bounds. -/
@[inline] def operandFacts (c : Context) (target source : SSA.Word) : StateM Cache Known :=
  if target matches .use .. || c.mayCycle.get
    then wordFacts c source else pure {}

@[inline] def propagate (c : Context) (v : SSA.Value) (d : Demand) : StateM Cache Demand := do
  let need := d.masks.get! v
  match v with
  | .param .. =>
    let some p := c.params[v]? | return d
    return p.inputs.foldl (fun out src => out.add src need) d
  | .result pc _ true =>
    let .step op .. := c.p.graph.sites[pc]!.instruction | return d
    match op with
    | .scalar _ (.project src ⟨true,[]⟩) | .borrow _ src ⟨false,[]⟩ => return d.input src need
    | .set _ w => return d.word w need
    | .select cmp _ a b x y =>
      let d := (d.word a all).word b all
      match compare? cmp (← wordFacts c a) (← wordFacts c b) with
      | some yes => return d.word (if yes then x else y) need
      | none => return (d.word x need).word y need
    | .bin f _ a b =>
      let (ma,mb) ← operands (operandFacts c) f a b need
      return (d.word a ma).word b mb
    | _ => return d
  | _ => return d

def drain (c : Context) (d : Demand) (cache : Cache) : Lean.Order.FlatOrder (({}, {}) : Demand × Cache) :=
  match d.pending with
  | [] => (d,cache)
  | v :: rest =>
    let (d,cache) := propagate c v {d with pending := rest} cache
    drain c d cache
partial_fixpoint

def solve (c : Context) (inputs : Inputs) (exits : Exits) : StateM Cache Demand :=
  drain c (seed c.p inputs exits)

/-- Look for a wide load eligible for bit-demand analysis. Forward maps pass
    the same complete sample to the mapper on either loop path. -/
def hasWide (p : CheckedProc) := p.decl.byteMap.all (·.reverseInput) && p.code.any fun
  | .step (.byteLoad _ _ _ l) .. | .step (.octetLoad _ _ _ l) .. => l.bytes > 1
  | _ => false

structure OutputUse where
  callee : String
  onSuccess : Array Mask
  onRefusal : Array Mask

structure Observation where
  plan : Plan
  arguments : Array Mask
  calls : Array OutputUse

def projection (c : Context) (demands : Demand) : StateM Cache Plan := do
  let mut out : Plan := {}
  for h : pc in [:c.p.graph.sites.size] do
    let .step op .. := c.p.graph.sites[pc].instruction | continue
    match op with
    | .byteLoad (.value _ _ (some v) _) _ _ layout | .octetLoad (.value _ _ (some v) _) _ _ layout =>
      if let some w := window? layout (demands.masks.getD v 0) then
        out := {out with windows := out.windows.insert pc w}
    | .cmp cmp a b =>
      if let some take ← comparisonAt c pc cmp a b then
        out := {out with decisions := out.decisions.insert pc take}
    | _ => pure ()
  return out

def analyze (p : CheckedProc) (formals : Array (Option UInt64)) : Plan := Id.run do
  unless hasWide p do return {}
  let c := contextOf p formals
  let run := do projection c (← solve c {} (fun _ _ => all))
  return run.run' {}

/-- On a shared word reference the mask describes the pointee's observed bits.
    Opaque uses observe every bit. Calls publish separate masks on each exit. -/
def observe (p : CheckedProc) (formals : Array (Option UInt64)) (inputs : Inputs) (exits : Exits) (wide : Bool) : Observation :=
  let c := contextOf p formals
  let run : StateM Cache Observation := do
    let d ← solve c inputs exits
    let arguments := p.decl.args.toArray.mapIdx fun i s =>
      if s.ty != .word && s.ty != .ref .word then all else if !s.live then 0 else
      if p.graph.valueAt? 0 i == some (.input i) then d.masks.getD (.input i) 0 else all
    let mut calls := #[]
    for site in p.graph.sites do
      let .step (.call name [] actuals []) .. := site.instruction | continue
      unless inputs.contains name do continue
      let need := fun (v : Option SSA.Value) => v.elim 0 fun x => d.masks.getD x 0
      let demand := fun (ok : Bool) => actuals.toArray.map fun
        | .value _ _ yes no => need (if ok then yes else no)
        | .place _ => all
      calls := calls.push ⟨name,demand true,demand false⟩
    let out ← if wide then projection c d else pure {}
    return ⟨out,arguments,calls⟩
  run.run' {}

end Vive.Core.BitDemand
