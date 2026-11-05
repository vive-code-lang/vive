-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.IR.Program
import Vive.Core.ByteLayout

namespace Vive.Core.BitDemand

abbrev Mask := UInt64
private def all : Mask := 0xffffffffffffffff

/-- Every lower bit can carry into the highest observed output bit. -/
def through (mask : Mask) : Mask :=
  let a := mask ||| (mask >>> 1)
  let b := a ||| (a >>> 2)
  let c := b ||| (b >>> 4)
  let d := c ||| (c >>> 8)
  let e := d ||| (d >>> 16)
  e ||| (e >>> 32)

structure Known where
  low : UInt64 := 0
  high : UInt64 := 0xffffffffffffffff
  zeros : Mask := 0
  ones : Mask := 0
  deriving Inhabited

private def literal (n : UInt64) : Known := ⟨n,n,~~~n,n⟩
private def interval (low high : UInt64) : Known := ⟨low,high,~~~(through high),0⟩
private def bitwise (zeros ones : Mask) : Known := ⟨ones,~~~zeros,zeros,ones⟩

private def Known.join (a b : Known) : Known :=
  ⟨min a.low b.low,max a.high b.high,a.zeros &&& b.zeros,a.ones &&& b.ones⟩

private def binKnown (op : Bin) (a b : Known) : Known :=
  if a.low == a.high && b.low == b.high then literal (op.eval a.low b.low) else match op with
  | .band => bitwise (a.zeros ||| b.zeros) (a.ones &&& b.ones)
  | .bor => bitwise (a.zeros &&& b.zeros) (a.ones ||| b.ones)
  | .xor => bitwise ((a.zeros &&& b.zeros) ||| (a.ones &&& b.ones))
                    ((a.zeros &&& b.ones) ||| (a.ones &&& b.zeros))
  | .add => if a.high ≤ all - b.high then interval (a.low+b.low) (a.high+b.high) else {}
  | .sub => if b.high ≤ a.low then interval (a.low-b.high) (a.high-b.low) else {}
  | .mul => if a.high.toNat*b.high.toNat < UInt64.size then interval (a.low*b.low) (a.high*b.high) else {}
  | .shr => if b.high < 64 then interval (a.low >>> b.high) (a.high >>> b.low) else {}
  | _ => {}

private def compare? (c : Cmp) (a b : Known) : Option Bool :=
  match c with
  | .eq => if a.high < b.low || b.high < a.low then some false else
    if a.low == a.high && b.low == b.high then some (a.low == b.low) else none
  | .lt => if a.high < b.low then some true else if b.high ≤ a.low then some false else none
  | .le => if a.high ≤ b.low then some true else if b.high < a.low then some false else none

private structure Context where
  p : CheckedProc
  formals : Array (Option UInt64)
  params : Std.HashMap SSA.Value SSA.Parameter

private abbrev Cache := Std.HashMap SSA.Value Known

private partial def known (c : Context) (v : SSA.Value) : StateM Cache Known := do
  match v with
  | .literal n => return literal n
  | .input i => return (c.formals[i]?.join.map literal).getD {}
  | _ => pure ()
  if let some result := (← get)[v]? then return result
  -- Recurrences initially have the full range. Intersecting their consumers'
  -- bit demands is still useful even when their forward bounds stay unknown.
  modify (·.insert v {})
  let read := fun (w : SSA.Word) => match w with
    | .literal n => pure (literal n) | .use src => known c src | .load _ => pure {}
  let compute : StateM Cache Known := do
    match v with
    | .param .. =>
      let some p := c.params[v]? | return {}
      let mut found : Option Known := none
      for (_,src) in p.incoming do
        let r ← known c src
        found := some (found.elim r (·.join r))
      return found.getD {}
    | .result pc _ true =>
      let .step op .. := c.p.graph.sites[pc]!.instruction | return {}
      match op with
      | .set _ x => read x
      | .bin f _ x y => return binKnown f (← read x) (← read y)
      | .select f _ a b x y =>
        match compare? f (← read a) (← read b) with
        | some yes => read (if yes then x else y)
        | none => return (← read x).join (← read y)
      | .byteLoad _ _ _ l | .octetLoad _ _ _ l => return interval 0 l.maxValue
      | _ => return {}
    | _ => return {}
  let result ← compute
  modify (·.insert v result)
  return result

private def wordFacts (c : Context) : SSA.Word → StateM Cache Known
  | .literal n => pure (literal n) | .use v => known c v | .load _ => pure {}

private def shifts (op : Bin) (need : Mask) (amount : Known) : Mask := Id.run do
  if amount.low == amount.high then
    return if op matches .shl then need >>> (amount.low % 64) else need <<< (amount.low % 64)
  let (lo,hi) := if amount.high < 64 then (amount.low.toNat,amount.high.toNat) else (0,63)
  let mut used : Mask := 0
  for i in [lo:hi+1] do
    used := used ||| (if op matches .shl then need >>> i.toUInt64 else need <<< i.toUInt64)
  return used

private structure Demand where
  masks : Std.HashMap SSA.Value Mask := {}
  pending : List SSA.Value := []

private def Demand.add (d : Demand) (v : SSA.Value) (need : Mask) : Demand := Id.run do
  unless v matches .result .. | .param .. | .input .. do return d
  let old := d.masks.getD v 0
  let more := need ||| old
  if more == old then return d
  return ⟨d.masks.insert v more,if v matches .input .. then d.pending else v :: d.pending⟩

private def Demand.word (d : Demand) (w : SSA.Word) (need : Mask) : Demand :=
  match w with | .use v => d.add v need | _ => d

private def Demand.input (d : Demand) (b : SSA.Binding) (need : Mask) : Demand :=
  match b with | .value _ (some v) .. => d.add v need | _ => d

private def Demand.observe (d : Demand) (op : Operation SSA.Binding SSA.Word) : Demand :=
  op.foldOperands d (fun s role b => match role,b with
    | .write,_ | .clear,_ => s
    | _,.value _ (some v) .. => s.add v all
    | _,_ => s) (fun s w => s.word w all)

abbrev Inputs := Std.HashMap String (Array Mask)
abbrev Exits := Bool → Nat → Mask

private def seed (p : CheckedProc) (inputs : Inputs) (exitMask : Exits) : Demand := Id.run do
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

private def solve (c : Context) (inputs : Inputs) (exits : Exits) : StateM Cache Demand := do
  let mut d := seed c.p inputs exits
  while true do
    let v :: rest := d.pending | break
    d := {d with pending := rest}
    let need := d.masks.get! v
    match v with
    | .param .. =>
      if let some p := c.params[v]? then
        for (_,src) in p.incoming do d := d.add src need
    | .result pc _ true =>
      let .step op .. := c.p.graph.sites[pc]!.instruction | continue
      match op with
      | .scalar _ (.project src ⟨true,[]⟩) | .borrow _ src ⟨false,[]⟩ => d := d.input src need
      | .set _ w => d := d.word w need
      | .select cmp _ a b x y =>
        d := (d.word a all).word b all
        match compare? cmp (← wordFacts c a) (← wordFacts c b) with
        | some yes => d := d.word (if yes then x else y) need
        | none => d := (d.word x need).word y need
      | .bin f _ a b =>
        let (ma,mb) ← match f with
          | .band => do pure (need &&& ~~~(← wordFacts c b).zeros, need &&& ~~~(← wordFacts c a).zeros)
          | .bor => do pure (need &&& ~~~(← wordFacts c b).ones, need &&& ~~~(← wordFacts c a).ones)
          | .xor => pure (need,need)
          | .shl | .shr => do pure (shifts f need (← wordFacts c b),63)
          | .add | .sub | .mul => pure (through need,through need)
          | _ => pure (all,all)
        d := (d.word a ma).word b mb
      | _ => pure ()
    | _ => pure ()
  return d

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
  let layouts := if logical.bigEndian then [.u8,.u16be,.u24be,.u32be,.u48be] else
    [.u8,.u16le,.u24le,.u32le,.u48le]
  let smaller : {l : ByteLayout // l.bytes < logical.bytes} ← (layouts : List ByteLayout).findSome? fun l =>
    if h : last-first+1 ≤ l.bytes ∧ l.bytes < logical.bytes then some ⟨l,h.2⟩ else none
  let low := min first (logical.bytes-smaller.val.bytes)
  have room : low ≤ logical.bytes - smaller.val.bytes := Nat.min_le_right _ _
  have := smaller.property
  let offset := if logical.bigEndian then logical.bytes-low-smaller.val.bytes else low
  return ⟨logical,smaller.val,offset,low*8,by dsimp [offset]; split <;> omega⟩

structure Plan where
  windows : Std.HashMap Nat Footprint := {}
  branches : Std.HashMap Nat Bool := {}
  deriving Inhabited

def Plan.read (p : Plan) (pc : Nat) (logical : ByteLayout) : Footprint :=
  p.windows.getD pc (.full logical)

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

private def projection (context : Context) (demands : Demand) : StateM Cache Plan := do
  let mut out : Plan := {}
  for h : pc in [:context.p.graph.sites.size] do
    let .step op .. := context.p.graph.sites[pc].instruction | continue
    match op with
    | .byteLoad (.value _ _ (some v) _) _ _ layout | .octetLoad (.value _ _ (some v) _) _ _ layout =>
      if let some w := window? layout (demands.masks.getD v 0) then
        out := {out with windows := out.windows.insert pc w}
    | .cmp f a b =>
      if let some take := compare? f (← wordFacts context a) (← wordFacts context b) then
        out := {out with branches := out.branches.insert pc take}
    | _ => pure ()
  return out

private def contextOf (p : CheckedProc) (formals : Array (Option UInt64)) : Context :=
  ⟨p,formals,Std.HashMap.ofList (p.graph.parameters.toList.map fun a => (a.value,a))⟩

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
