-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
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
  info.foldl (fun ps u => u.parents.foldl (fun ps (child,parent) => ps.modify child (parent :: ·)) ps) declared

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

def transfer (canRefuse : Op → Bool) (code : Array Instr) (info : Array Uses)
    (parents children : Analysis.Links) (pc : Nat) (live : Array Nat) :=
  let ins := code[pc]!
  let seed := demands canRefuse ins info[pc]! live
  if seed == live[pc]! then seed else
    let known := match ins with
      | .jump dst => retained children seed live[dst]!
      | .step op yes no => retained children seed live[yes]! |||
          (if yes != no && canRefuse op then retained children seed live[no]! else 0)
      | _ => 0
    -- Known slots form a closed subset of the seed. Mark the whole
    -- seed seen so reaching a known parent cannot schedule it again.
    Analysis.BitClosure.walk parents ⟨seed,seed ^^^ known⟩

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

def restrictParents (tracked : BitMask) (parents : Analysis.Links) : Analysis.Links :=
  parents.mapIdx fun i roots => if tracked.contains i then roots.filter tracked.contains else []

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
  let links := restrictParents tracked parents
  let info := retainPositions can d slots tracked code raw
  (info.map (Uses.narrow tracked),links,children)

/-- Bits in the forward projection name individual child–parent links. -/
private structure Bindings where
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

/-- Extend a demand closed under fixed links by the changing links active
    at this site. Newly required parents can have their own parents. -/
private def Bindings.close (table : Array Bindings) (fixed : Analysis.Links)
    (active varying seen todo : BitMask) : BitMask :=
  if todo == 0 then seen else
    let b := Analysis.BitClosure.lowest todo
    let seed := table[b.log2]!.edges.foldl (init:=seen) fun m (p,link) =>
      if active &&& link == 0 then m else m ||| bit p
    let next := Analysis.BitClosure.walk fixed ⟨seed,seed ^^^ seen⟩
    Bindings.close table fixed active varying next ((todo - b) ||| ((next ^^^ seen) &&& varying))
partial_fixpoint

/-- For a reassigned child, each read keeps the parents of the reaching
    bindings. Move just these links out of the fixed dependency graph. -/
def loanDemand (can : Op → Bool) (code : Array Instr) (info : Array Uses)
    (parents children : Analysis.Links) : Array Nat := Id.run do
  if parents.all List.isEmpty then return liveBefore can code info #[] #[]
  let mut varying := 0
  let mut count := 0
  let mut bindings : Array Bindings := #[]
  let mut fixed := parents
  -- Only inferred links occur in Uses.parents. Explicit origins stay fixed.
  for u in info do
    for (i,_) in u.parents do
      let roots := fixed.neighbors i
      unless !u.read.contains i && roots.any (fun p => !u.parents.contains (i,p)) do continue
      let edges := roots.zipIdx count |>.map fun (j,k) => (j,bit k)
      let bits := BitMask.full edges.length <<< count
      if bindings.isEmpty then bindings := Array.replicate parents.size default
      bindings := bindings.set! i ⟨edges,bits⟩
      count := count + edges.length
      varying := varying ||| bit i
      fixed := fixed.set! i []
  if bindings.isEmpty then return liveBefore can code info parents children
  let updates := info.map fun u =>
    let affected : BitMask := varying &&& (u.yes.written ||| u.no.written ||| u.no.live)
    Bindings.project bindings u affected {}
  let mask := BitMask.full count
  let active := (Positions.Projection.mk can mask code updates).walk
    [(0,mask)] (Array.replicate code.size none)
  return backwardBits code fun pc live =>
    let seed := transfer can code info fixed children pc live
    Bindings.close bindings fixed (active[pc]!.getD 0) varying seed (seed &&& varying)

end Vive.Core.Check.LoanLiveness
