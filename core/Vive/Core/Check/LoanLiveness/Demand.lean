-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.BitMask.Indices
import Vive.Analysis.BitClosure
import Vive.Analysis.Indexed.Array
import Vive.Core.DeferredIndex
import Vive.Core.IR.ControlFlow
import Vive.Core.Check.SlotNames
import Vive.Core.Check.LoanLiveness.Uses

/-! Track scoped positions forward, then close backward demands over surviving parents. -/
namespace Vive.Core.Check.LoanLiveness

open BitMask (bit)

def parentsOf (slots : Array Slot) (info : Array Uses) : Analysis.Links :=
  let byName := deferredIndex fun _ => SlotNames.build slots
  let declared : Analysis.Links := Analysis.Indexed.foldlArray slots (Array.replicate slots.size []) fun ps i s =>
    s.roots.foldl (fun ps n =>
      match byName.get[n]? with
      | some j => ps.modify i (j :: ·)
      | none => ps) ps
  info.foldl (fun ps u => u.parents.foldl (fun ps (child,parent) =>
    if (ps.neighbors child).contains parent then ps else ps.modify child (parent :: ·)) ps) declared

def canRefuse (withoutErr : Std.HashSet String) : Op → Bool
  | .call name _ _ [] => !withoutErr.contains name
  | op => op.canTakeFailure

namespace Positions

abbrev Arrival := Nat × Nat
abbrev Table := Array (Option Nat)

def select (slots : Array Slot) (tracked : BitMask) :=
  Analysis.Indexed.foldlArray slots 0 fun bits i s =>
    if s.origins.isSome && !s.ty.isLoan && tracked.contains i then bits ||| bit i else bits

def entry (d : Proc) (positions : BitMask) :=
  Analysis.Indexed.foldl d.args 0 fun bits i s =>
    if s.live && positions.contains i then bits ||| bit i else bits

structure Projection where
  can : Op → Bool
  mask : Nat
  code : Array Instr
  info : Array Uses

@[inline] def after (mask bits : Nat) (e : Edge) := without bits e.written ||| (mask &&& e.live)

@[inline] def Projection.send (c : Projection) (pc current : Nat) (pending : List Arrival) : List Arrival :=
  let u := c.info[pc]!
  match c.code[pc]! with
  | .jump dst => (dst,current) :: pending
  | .step op yes no =>
    let todo := (yes,after c.mask current u.yes) :: pending
    if c.can op then (no,after c.mask current u.no) :: todo else todo
  | _ => pending

@[inline] def Projection.advance (c : Projection) (x : Arrival) (pending : List Arrival) (seen : Table) :=
  let (pc,incoming) := x
  let old := seen[pc]!
  let current := old.getD 0 ||| incoming
  if old == some current then (pending,seen)
  else (c.send pc current pending,seen.set! pc (some current))

def Projection.walk (c : Projection) (todo : List Arrival) (seen : Table) : Table :=
  match todo with
  | [] => seen
  | x :: rest =>
    let (next,seen) := c.advance x rest seen
    c.walk next seen
partial_fixpoint

def Projection.solve (c : Projection) (d : Proc) :=
  c.walk [(0,entry d c.mask)] (Array.replicate c.code.size none)

end Positions

/-- A live scoped value retains its root even on a path that only unwinds.
    Project its possible occupancy forwards before computing backwards uses. -/
def retainPositions (canRefuse : Op → Bool) (d : Proc) (slots : Array Slot) (mask : Nat)
    (code : Array Instr) (info : Array Uses) : Array Uses :=
  let positions := Positions.select slots mask
  if positions == 0 then info else
    let seen := (Positions.Projection.mk canRefuse positions code info).solve d
    info.mapIdx fun pc u => {u with read := u.read ||| seen[pc]!.getD 0}

open Vive.Analysis.BitClosure (close)

/-- Values needed by the local read or by an exit before its writes. -/
@[inline] def demands (canRefuse : Op → Bool) (ins : Instr) (u : Uses) (live : Array Nat) : Nat :=
  let next := match ins with
    | .step op yes no => without live[yes]! u.yes.written |||
        (if canRefuse op then without live[no]! u.no.written else 0)
    | .jump dst => live[dst]!
    | _ => 0
  u.read ||| next

/-- A successor already includes every required parent. Losing a
    single slot preserves closure if none of its children survive. -/
@[inline] def retained (children : Analysis.Links) (seed old : Nat) :=
  let keep : BitMask := old &&& seed
  if keep == old then old else
    let removed := old ^^^ keep
    let i := removed.log2
    if removed == bit i && (children.neighbors i).all (!keep.contains ·) then keep else 0

/-- Skip the part already closed in a successor with the same parent links. -/
@[inline] def carryDemand (can : Op → Bool) (ins : Instr) (u : Uses)
    (children : Analysis.Links) (same : Nat → Bool)
    (walk : Analysis.BitClosure.State → Nat) (pc : Nat) (live : Array Nat) :=
  let seed := demands can ins u live
  if seed == live[pc]! then seed else
    let kept := fun dst => if same dst then retained children seed live[dst]! else 0
    let known := match ins with
      | .jump dst => kept dst
      | .step op yes no => kept yes ||| (if yes != no && can op then kept no else 0)
      | _ => 0
    walk ⟨seed,seed ^^^ known⟩

def transfer (can : Op → Bool) (code : Array Instr) (info : Array Uses)
    (parents children : Analysis.Links) (pc : Nat) (live : Array Nat) :=
  carryDemand can code[pc]! info[pc]! children (fun _ => true)
    (Analysis.BitClosure.walk parents) pc live

/-- If no parent link survives, local demand is already closed.
    Choose the transfer once before visiting the worklist. -/
def liveBefore (canRefuse : Op → Bool) (code : Array Instr) (info : Array Uses)
    (parents children : Analysis.Links) : Array Nat :=
  let step := if parents.all List.isEmpty then
      fun pc live => demands canRefuse code[pc]! info[pc]! live
    else transfer canRefuse code info parents children
  backwardBits code step

def localLoans (d : Proc) (slots : Array Slot) :=
  let arity := d.args.length
  Analysis.Indexed.filterMapArray slots fun i s =>
    if i ≥ arity && s.ty.isLoan && s.byteSource.isNone then some i else none

/-- A write that supplies fewer than the slot's possible lenders. -/
private def Uses.varies (u : Uses) (i : Nat) (roots : List Nat) :=
  !u.read.contains i && roots.any (fun p => !u.parents.contains (i,p))

/-- At a join, arms can supply a loan through different shared parents.
    Retire those adapters while keeping the backing lenders. Elsewhere
    preserve direct dependencies, including call argument lifetimes. -/
@[macro_inline] def keepsParent (raw : Array Uses) (slots : Array Slot) (mask : BitMask) (parents children : Analysis.Links) : Nat → Nat → Bool :=
  let shared := (BitMask.indices slots.size mask).filter fun i =>
    slots[i]!.ty matches .ref _ | .slice _
  let choices := shared.filter fun i =>
    slots[i]!.origins.isNone && (parents.neighbors i matches _ :: _ :: _)
  if choices.isEmpty then fun _ _ => true else
    let shared := maskOf shared
    let choices := maskOf choices
    let joined := raw.foldl (fun seen u => u.parents.foldl (fun (bits : BitMask) (i,_) =>
      if choices.contains i && !bits.contains i && u.varies i (parents.neighbors i) then bits ||| bit i
      else bits) seen) 0
    let retiring := without shared (close children (without mask shared))
    fun i j => !joined.contains i || !retiring.contains j

def restrictParents (tracked : BitMask) (parents : Analysis.Links) (keep : Nat → Nat → Bool) : Analysis.Links :=
  parents.mapIdx fun i roots =>
    if tracked.contains i then roots.filter (fun j => tracked.contains j && keep i j) else []

/-- Keep the shared empty edge for operations that preserve their inputs. -/
@[inline] def Edge.narrow (tracked : BitMask) : Edge → Edge
  | e@⟨written,live⟩ =>
    if written == 0 && live == 0 then e else ⟨written &&& tracked, live &&& tracked⟩

def Uses.narrow (tracked : BitMask) (u : Uses) : Uses :=
  {u with read := u.read &&& tracked, yes := u.yes.narrow tracked, no := u.no.narrow tracked}

/-- Children can keep a local loan alive. Resolve the parent links of
    those children, then restrict masks and links to the tracked values. -/
@[inline] def dependencies (can : Op → Bool) (d : Proc) (slots : Array Slot) (mask : Nat)
    (code : Array Instr) (raw : Array Uses) : Array Uses × Analysis.Links × Analysis.Links :=
  let parents : Analysis.Links := parentsOf slots raw
  let children := Analysis.Links.transpose parents.size parents.neighbors
  let tracked := close children mask
  let links := restrictParents tracked parents (keepsParent raw slots mask parents children)
  let info := retainPositions can d slots tracked code raw
  (info.map (Uses.narrow tracked),links,children)

/-- Bits in the forward projection name individual child–parent links. -/
private structure Bindings where
  first : Nat
  edges : List (Nat × BitMask)
  mask : BitMask
  deriving Inhabited

/-- Give each changing lender link one bit. A write replaces a binding,
    while an update can retain the previous lenders. -/
private def Bindings.update (u : Uses) (c : Bindings) (child : Nat) (issued : Uses) : Uses :=
  let binds := c.edges.foldl (init:=0) fun m (p,b) =>
    if u.parents.contains (child,p) then m ||| b else m
  let add := fun (e issued : Edge) => {
    written := if e.written.contains child && !u.read.contains child then
      issued.written ||| c.mask else issued.written
    live := if e.live.contains child then issued.live ||| binds else issued.live : Edge}
  {yes := add u.yes issued.yes, no := add u.no issued.no}

private def Bindings.project (table : Array Bindings) (u : Uses)
    (todo : BitMask) (issued : Uses) : Uses :=
  if todo == 0 then issued else
    let b := Analysis.BitClosure.lowest todo
    let i := b.log2
    Bindings.project table u (todo - b) (Bindings.update u table[i]! i issued)
partial_fixpoint

structure BindingSites where
  live : Positions.Table
  select : BitMask → Nat → Option BitMask

@[inline] def BindingSites.mask (s : BindingSites) (pc : Nat) := s.live[pc]!.getD 0

/-- Select the possible parent links at each site. Each child uses
    consecutive bits in the projection, in parent-list order. -/
def activeBindings (can : Op → Bool) (code : Array Instr) (info : Array Uses)
    (parents : Analysis.Links) : Option BindingSites := Id.run do
  if parents.all List.isEmpty then return none
  let mut varying := 0
  let mut count := 0
  let mut bindings : Array Bindings := #[]
  -- Only inferred links occur in Uses.parents. Explicit origins stay fixed.
  for u in info do
    for (i,_) in u.parents do
      if varying.contains i then continue
      let roots := parents.neighbors i
      unless u.varies i roots do continue
      let edges := roots.zipIdx count |>.map fun (j,k) => (j,bit k)
      let bits := BitMask.full edges.length <<< count
      if bindings.isEmpty then bindings := Array.replicate parents.size default
      bindings := bindings.set! i ⟨count,edges,bits⟩
      count := count + edges.length
      varying := varying ||| bit i
  if bindings.isEmpty then return none
  let updates := info.map fun u =>
    let affected : BitMask := varying &&& (u.yes.written ||| u.no.written ||| u.no.live)
    Bindings.project bindings u affected {}
  let mask := BitMask.full count
  let active := (Positions.Projection.mk can mask code updates).walk
    [(0,mask)] (Array.replicate code.size none)
  return some ⟨active,fun bits i =>
    if varying.contains i then some (bits >>> bindings[i]!.first) else none⟩

def keepLinks (bits : BitMask) : List Nat → List Nat
  | [] => []
  | p :: rest =>
    if bits == 0 then [] else
      let tail := keepLinks (bits >>> 1) rest
      if bits.contains 0 then p :: tail else tail

def selectedLinks (mask : Option BitMask) (roots : List Nat) : List Nat :=
  match mask with
  | none => roots
  | some bits => keepLinks bits roots

/-- Select links on demand. A procedure can have many more slots
    than any one instruction reaches. -/
def walkBindings (parents : Analysis.Links) (active : Nat → Option BitMask)
    (s : Analysis.BitClosure.State) : BitMask :=
  if s.pending == 0 then s.seen else
    let b := Analysis.BitClosure.lowest s.pending
    let i := b.log2
    let roots := selectedLinks (active i) (parents.neighbors i)
    let next := roots.foldl Analysis.BitClosure.State.discover {s with pending := s.pending - b}
    walkBindings parents active next
partial_fixpoint

def BindingSites.transfer (s : BindingSites) (can : Op → Bool) (code : Array Instr)
    (info : Array Uses) (parents children : Analysis.Links) (pc : Nat) (live : Array Nat) :=
  let here := s.mask pc
  carryDemand can code[pc]! info[pc]! children (fun dst => s.mask dst == here)
    (walkBindings parents (s.select here)) pc live

def loanDemand (can : Op → Bool) (code : Array Instr) (info : Array Uses)
    (parents children : Analysis.Links) : Array Nat :=
  match activeBindings can code info parents with
  | none => liveBefore can code info parents children
  | some active => backwardBits code (active.transfer can code info parents children)

end Vive.Core.Check.LoanLiveness
