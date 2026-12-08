-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.SSA.WordFacts

namespace Vive.Core.BitDemand
open SSA.WordFacts

abbrev Mask := UInt64
private def all : Mask := 0xffffffffffffffff

def shifts (op : Bin) (need : Mask) (amount : Known) : Mask := Id.run do
  if amount.low == amount.high then
    return if op matches .shl then need >>> (amount.low % 64) else need <<< (amount.low % 64)
  let (lo,hi) := if amount.high < 64 then (amount.low.toNat,amount.high.toNat) else (0,63)
  let mut used : Mask := 0
  for i in [lo:hi+1] do
    used := used ||| (if op matches .shl then need >>> i.toUInt64 else need <<< i.toUInt64)
  return used

/-- Required operand bits for the currently observed result bits. -/
@[inline] def operands [Monad m] (facts : α → m Known) (f : Bin) (a b : α) (need : Mask) : m (Mask × Mask) :=
  match f with
  | .band => do pure (need &&& ~~~(← facts b).zeros, need &&& ~~~(← facts a).zeros)
  | .bor => do pure (need &&& ~~~(← facts b).ones, need &&& ~~~(← facts a).ones)
  | .xor => pure (need,need)
  | .shl | .shr => do pure (shifts f need (← facts b),63)
  | .add | .sub | .mul => pure (through need,through need)
  | _ => pure (all,all)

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
      let (ma,mb) ← operands (wordFacts c) f a b need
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

/-- Every physical read lives inside the logical access whose success or refusal
    Core observes. Both backends take the checked extent from this record. -/
structure Footprint where
  logical : ByteLayout
  layout : ByteLayout
  offset : Nat
  shift : Nat
  within : offset + layout.bytes ≤ logical.bytes
  deriving Repr

def Footprint.full (logical : ByteLayout) : Footprint :=
  ⟨logical,logical,0,0,by simp⟩

instance : Inhabited Footprint := ⟨.full .u8⟩

theorem Footprint.fits (f : Footprint) {index extent : Nat} (admitted : index + f.logical.bytes ≤ extent) :
    index + f.offset + f.layout.bytes ≤ extent := by
  have := f.within
  omega

def window? (logical : ByteLayout) (need : Mask) : Option Footprint := do
  let bytes := (List.range logical.bytes).filter fun i => (need >>> (i*8).toUInt64) &&& 255 != 0
  let first ← bytes.head?
  let last ← bytes.getLast?
  -- Narrow to a single native integer load. Reading a three-byte prefix
  -- of a four-byte field would split that load and its vector lanes.
  let layouts := if logical.bigEndian then [.u8,.u16be,.u32be] else [.u8,.u16le,.u32le]
  let smaller : {l : ByteLayout // l.bytes < logical.bytes} ← (layouts : List ByteLayout).findSome? fun l =>
    if h : last-first+1 ≤ l.bytes ∧ l.bytes < logical.bytes then some ⟨l,h.2⟩ else none
  let low := min first (logical.bytes-smaller.val.bytes)
  have room : low ≤ logical.bytes - smaller.val.bytes := Nat.min_le_right _ _
  have := smaller.property
  let offset := if logical.bigEndian then logical.bytes-low-smaller.val.bytes else low
  return ⟨logical,smaller.val,offset,low*8,by dsimp [offset]; split <;> omega⟩

structure Plan where
  decisions : Std.HashMap Nat Bool := {}
  windows : Std.HashMap Nat Footprint := {}
  deriving Inhabited


def Plan.read (p : Plan) (pc : Nat) (logical : ByteLayout) : Footprint :=
  match p.windows[pc]? with
  | some f => if f.logical = logical then f else .full logical
  | none => .full logical

theorem Plan.read_logical (p : Plan) (pc : Nat) (logical : ByteLayout) :
    (p.read pc logical).logical = logical := by
  unfold read
  split
  · split <;> first | assumption | rfl
  · rfl

theorem Plan.read_within (p : Plan) (pc : Nat) (logical : ByteLayout) :
    (p.read pc logical).offset + (p.read pc logical).layout.bytes ≤ logical.bytes := by
  simpa only [read_logical] using (p.read pc logical).within

def hasWide (p : CheckedProc) := p.code.any fun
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
