-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Analysis.Indexed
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
  op.foldOperands d (fun s role b => match role with
    | .write | .clear => s
    | _ => s.input b all) (fun s w => s.word w all)

abbrev Inputs := Std.HashMap String (Array Mask)
abbrev Exits := Bool → Nat → Mask

/-- Pure definitions defer to their users. Loads demand their index.
    Direct calls can supply narrower masks for the actual arguments. -/
@[inline] def roots (slots : Thunk (Array Slot)) (inputs : Inputs) (op : Operation SSA.Binding SSA.Word)
    (skip : α) (opaqueUse : Operation SSA.Binding SSA.Word → α) (index : SSA.Word → α)
    (call : Array Mask → List SSA.Binding → α) : α :=
  match op with
  | .scalar (.value ..) (.project _ ⟨true,[]⟩) => skip
  | .borrow _ src ⟨false,[]⟩ => if slots.get[src.home]!.ty == .word then skip else opaqueUse op
  | .drop b => if slots.get[b.home]!.ty == .ref .word then skip else opaqueUse op
  | .set (.value ..) _ | .bin _ (.value ..) .. | .select _ (.value ..) .. => skip
  | .byteLoad (.value ..) _ idx _ | .octetLoad (.value ..) _ idx _ => index idx
  | .call name [] args [] => match inputs[name]? with
    | some needs => call needs args
    | none => opaqueUse op
  | _ => opaqueUse op

def seed (p : CheckedProc) (inputs : Inputs) (exitMask : Exits) : Demand :=
  let slots := p.decl.indexedSlots
  p.graph.sites.foldl (init := {}) fun d site =>
    match site.instruction with
    | .ret ok => site.returns.foldl (fun s r => s.add r.value (exitMask ok r.home)) d
    | .step op .. =>
      roots slots inputs op d d.observe (fun i => d.word i all) fun needs args =>
        Analysis.Indexed.foldl args d fun s j b => inline (s.input b needs[j]!)
    | _ => d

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

def analyze (p : CheckedProc) (formals : Array (Option UInt64)) : Plan :=
  if hasWide p then
    let c := contextOf p formals
    let (d,s) := solve c {} (fun _ _ => all) {}
    (projection c d s).1
  else {}

def inputBits (p : CheckedProc) (d : Demand) (i : Nat) (a : Slot) :=
  if a.ty != .word && a.ty != .ref .word then all else if !a.live then 0 else
  if p.graph.valueAt? 0 i == some (.input i) then d.masks.getD (.input i) 0 else all

@[inline] def outputBits (d : Demand) (ok : Bool) : SSA.Binding → Mask
  | .value _ _ y n => (if ok then y else n).elim 0 (fun v => d.masks.getD v 0)
  | .place _ => all

def output (d : Demand) (callee : String) (args : List SSA.Binding) : OutputUse :=
  let actuals := args.toArray
  ⟨callee,actuals.map (outputBits d true),actuals.map (outputBits d false)⟩

def proposal (ins : Inputs) (d : Demand) (site : SSA.Site) : Option OutputUse := match site.instruction with
  | .step (.call name [] args []) .. => if ins.contains name then some (output d name args) else none
  | _ => none

/-- On a shared word reference the mask describes the pointee's observed bits.
    Opaque uses observe every bit. Calls publish separate masks on each exit. -/
def observe (p : CheckedProc) (formals : Array (Option UInt64)) (inputs : Inputs) (exits : Exits) (wide : Bool) : Observation :=
  let c := contextOf p formals
  let (d,s) := solve c inputs exits {}
  let arguments := p.decl.args.toArray.mapIdx (inputBits p d)
  let calls := p.graph.sites.filterMap (proposal inputs d)
  ⟨if wide then (projection c d s).1 else {},arguments,calls⟩

end Vive.Core.BitDemand
