-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Analysis.BitClosure
import Vive.Core.IR.Program
import Vive.Core.ValueInputs
import Vive.Core.SourceScope

namespace Vive.Core.Check.LoanLiveness

/-- Reads before an operation and definitions on each exit. Failure of a primitive
    preserves its inputs. Calls use the callee's two occupancy signatures. -/
structure Edge where
  written : BitMask := 0
  live : BitMask := 0
  deriving Inhabited

structure Uses where
  read : BitMask := 0
  yes : Edge := {}
  no : Edge := {}
  parents : List (Nat × Nat) := []
  deriving Inhabited

open BitMask (bit)

def without (set removed : Nat) := set ^^^ (set &&& removed)

private def Edge.after (e : Edge) (bits : Nat) : Nat :=
  without bits e.written ||| e.live

private def Edge.define (e : Edge) (i : Nat) (live : Bool) : Edge :=
  ⟨e.written ||| bit i, if live then e.live ||| bit i else e.live⟩

def maskOf (indices : List Nat) := indices.foldl (fun b i => b ||| bit i) 0

def uses (callees : Std.HashMap String Proc) (d : Proc) (slots : Array Slot) : Instr → Uses
  | .ret ok => {read := d.args.zipIdx.foldl (fun bits (s,i) =>
      if d.liveOnExit ok s then bits ||| bit i else bits) 0}
  | .step (.call name _ args windows) .. => Id.run do
    let callee := callees.get! name
    let mut info : Uses := {}
    let actual := fun n => (callee.args.findIdx? (·.name == n)).bind (args[·]?)
    for (formal,i) in callee.args.zip args do
      if formal.live then info := {info with read := info.read ||| bit i}
      let returned := fun ok => callee.liveOnExit ok formal
      info := {info with yes := info.yes.define i (returned true), no :=
        if windows.isEmpty then info.no.define i (returned false) else
          {info.no with live := info.no.live ||| (if returned false then bit i else 0)}}
      if slots[i]!.origins.isNone then
        for n in formal.roots do
          if let some parent := actual n then info := {info with parents := (i,parent) :: info.parents}
    return info
  | .step (.endLoans loans) .. =>
    let read := maskOf loans
    {read, yes := {written := read}}
  | .step op .. =>
    let read := fun (u : Uses) i => {u with read := u.read ||| bit i}
    let info := op.foldOperands ({} : Uses) (fun u role i => match role with
      | .read | .address | .actual => read u i
      | .update => {(read u i) with yes := u.yes.define i true}
      | .write => {u with yes := u.yes.define i true}
      | .take => {(read u i) with yes := u.yes.define i false}
      | .clear => {u with yes := u.yes.define i false}) (fun u _ => u)
    let parents := match op with
      | .host (.shareBytes dst src) | .lendOctets dst src | .object (.lend dst src ..) | .object (.view dst src ..) | .object (.project dst src ..)
      | .borrow dst src _ | .borrowCell dst src _
      | .openSlice dst src .. | .openSpan dst src .. | .openWindow ⟨dst,src,_,_,_⟩
      | .compactLast dst src | .move src dst => [(dst,src)]
      | .host (.table dst home rows) => (home :: rows).map (dst, ·)
      | .host (.get dst src _) => if slots[dst]!.ty == Ty.bytes then [(dst,src)] else []
      | .caseOf src _ fields _ | .unpack src fields => fields.map (·,src)
      | _ => []
    {info with parents := parents.filter fun (i,_) => slots[i]!.ty.isLoan && slots[i]!.origins.isNone}
  | _ => {}

def parentsOf (slots : Array Slot) (info : Array Uses) : Array (List Nat) := Id.run do
  let byName := Std.HashMap.ofList ((slots.toList.map (·.name)).zipIdx.reverse)
  let mut parents := Array.replicate slots.size []
  for (s,i) in slots.toList.zipIdx do
    for n in s.roots do
      if let some j := byName[n]? then parents := parents.modify i (j :: ·)
  for u in info do
    for (child,parent) in u.parents do parents := parents.modify child (parent :: ·)
  return parents

namespace Positions

abbrev Arrival := Nat × Nat
abbrev Table := Array (Option Nat)

def select (slots : Array Slot) (tracked : BitMask) := slots.toList.zipIdx.foldl (fun bits (s,i) =>
  if tracked.contains i && !s.ty.isLoan && s.origins.isSome then bits ||| bit i else bits) 0

def entry (d : Proc) (positions : BitMask) := d.args.zipIdx.foldl (fun bits (s,i) =>
  if s.live && positions.contains i then bits ||| bit i else bits) 0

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
    known ||| close parents (without seed known)

def liveBefore (canRefuse : Op → Bool) (code : Array Instr) (info : Array Uses)
    (parents children : Analysis.Links) : Array Nat :=
  backwardBits code (transfer canRefuse code info parents children)

/-- A dispatch and its worker calls form one borrow scope. Carry lifetime
    ends across its internal edges to the four joined continuations. -/
def holdUntilJoin (code : Array Instr) (info : Array Uses) (live : Array Nat) :
    Array Nat × Std.HashSet Nat := Id.run do
  let mut live := live
  let mut first := {}
  for h : pc in [:code.size] do
    let .step .joinStart left _ := code[pc] | continue
    let .step _ yes no := code[left]! | continue
    first := first.insert left
    let both := live[left]! ||| live[pc]!
    live := live.set! left both
    live := live.modify yes (· ||| info[left]!.yes.after both)
    live := live.modify no (· ||| info[left]!.no.after both)
  return (live,first)

/-- For a rejected slot, each successor records whether the edge
    binds the holder, vacates it or preserves its incoming binding. -/
def bindingEffects (p : Program) (d : Proc) (code : Array Instr) (holder : Nat) :
    Array (List (Nat × Option Bool)) :=
  let slots := d.slots.toArray
  let callees := Std.HashMap.ofList (p.procs.map fun q => (q.name,q))
  code.map fun ins =>
    let u := uses callees d slots ins
    ins.edges none fun _ ok =>
      let e := if ok then u.yes else u.no
      if e.live.contains holder then (if u.read.contains holder then none else some true)
      else if e.written.contains holder then some false else none

def locateBindings (d : Proc) (code : Array Instr) (pc holder : Nat) (edges : Array (List (Nat × Option Bool))) :
    List String := Id.run do
  let slots := d.slots.toArray
  let reaches := backwardBits code fun i live =>
    if i == pc || edges[i]!.any (fun (dst,change) => change.isNone && live[dst]! != 0) then 1 else 0
  let slot := slots[holder]!
  let mut sites : Std.TreeSet String := {}
  if reaches[0]! != 0 && slot.live then sites := sites.insert (slot.location.getD d.location)
  for h : i in [:edges.size] do
    if edges[i].any (fun (dst,change) => change == some true && reaches[dst]! != 0) then
      sites := sites.insert d.body[i]!.location
  return sites.toList

/-- Reconstruct the reaching bindings for a rejected access using the same
    per-exit effects as the lifetime solve. Carry one demand backwards until
    the slot is bound or vacated. Successful admission keeps no history. -/
def bindingSites (p : Program) (d : Proc) (code : Array Instr) (pc holder : Nat) : List String :=
  locateBindings d code pc holder (bindingEffects p d code holder)

structure Lender where
  root : Nat
  issue : Op

/-- Decisions for the original instruction positions. Inserting an
    edge-local lifetime end uses these facts at the source and target. -/
structure Plan where
  slots : Array Slot
  locals : List Nat
  mask : Nat
  lenders : Std.HashMap Nat Lender
  canRefuse : Op → Bool
  info : Array Uses
  live : Array Nat
  first : Std.HashSet Nat

def canRefuse (withoutErr : Std.HashSet String) : Op → Bool
  | .call name _ _ [] => !withoutErr.contains name
  | op => op.canTakeFailure

def localLoans (d : Proc) (slots : Array Slot) := slots.toList.zipIdx.filterMap fun (s,i) =>
  if i ≥ d.args.length && s.ty.isLoan && s.byteSource.isNone then some i else none

def restrictParents (tracked : BitMask) (parents : Analysis.Links) : Analysis.Links :=
  parents.mapIdx fun i roots => if tracked.contains i then roots.filter tracked.contains else []

def Uses.narrow (tracked : BitMask) (u : Uses) : Uses :=
  let narrow := fun (e : Edge) => {written := e.written &&& tracked, live := e.live &&& tracked : Edge}
  {u with read := u.read &&& tracked, yes := narrow u.yes, no := narrow u.no}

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

def collectLender (loans : Std.HashMap Nat Lender) (ins : Instr) :=
  if let .step op .. := ins then
    match op.lend? with
    | some (view,root) => loans.insert view ⟨root,op⟩
    | none => loans
  else loans

/-- Reuse the representation selected when issuing the loan. -/
def restore (view : Nat) (lender : Lender) (child : Ty) : Op :=
  match lender.issue with
  | .object (.lend _ _ count elem) => .object (.restore lender.root view count elem child.isExclusiveView)
  | _ => .returnOctets view lender.root (child == .mutbytes)

def restoreName (op : Op) :=
  if op matches .object _ then "return elements" else "return octets"

def plan (callees : Std.HashMap String Proc) (withoutErr : Std.HashSet String) (d : Proc)
    (code : Array Instr) : Plan :=
  let body := ValueInputs.bodyScope d
  let slots := body.slots.toArray
  let locals := localLoans d slots
  let mask := maskOf locals
  let lenders := code.foldl collectLender {}
  let canRefuse := canRefuse withoutErr
  let raw := code.map (uses callees body slots)
  let (info,parents,children) := dependencies canRefuse d slots mask code raw
  let (live,first) := holdUntilJoin code info (liveBefore canRefuse code info parents children)
  {slots,locals,mask,lenders,canRefuse,info,live,first}

private abbrev loanIds (bits : Nat) (ids : List Nat) := ids.filter bits.testBit

/-- Extract each word once instead of shifting an arbitrary-precision mask per slot. -/
private def byWord (bits : BitMask) (ids : List Nat) :=
  let n := bits.log2/64 + 1
  if bits < 2^64 || (ids.drop n).isEmpty then ids.filter bits.contains else
    let words := Array.ofFn fun k : Fin n => (bits >>> (64*k.val)).toUInt64
    ids.filter fun i =>
      if h : i/64 < words.size then BitMask.wordContains words[i/64] (i%64) else bits.contains i

@[csimp] private theorem loanIds_eq : loanIds = byWord := by
  funext bits ids
  simp only [byWord]
  split
  · rfl
  unfold loanIds
  congr 1
  funext i
  split
  · rw [BitMask.wordContains_nat _ (show i%64 < 64 by omega),Array.getElem_ofFn]
    change bits.testBit i = ((bits >>> (64*(i/64))) % 2^64).testBit (i%64)
    rw [Nat.testBit_mod_two_pow,Nat.testBit_shiftRight]
    simp [show i%64 < 64 by omega,show 64*(i/64) + i%64 = i by omega]
  · rfl

/-- Prepend a release at the end of the current graph, pointing to
    the previous destination. A returned descriptor points to
    the lifetime end or a previously inserted return. -/
def Plan.edge (p : Plan) (d : Proc) (pc dst : Nat) (e : Edge)
    (ops : Array Instr) (lines : Array Line) : Nat × Array Instr × Array Line :=
  let ends := p.mask &&& without (e.after p.live[pc]!) p.live[dst]!
  if ends == 0 then (dst,ops,lines) else
    let loans := loanIds ends p.locals
    let line := {location := d.body[pc]!.location, content := "end loans" :: loans.map (p.slots[·]!.name) : Line}
    let next := (ops.size,ops.push (.step (.endLoans loans) dst dst),lines.push line)
    if p.lenders.isEmpty then next else
      loans.foldl (init := next) fun (pc,ops,lines) i =>
        match p.lenders[i]? with
        | none => (pc,ops,lines)
        | some loan =>
          let op := restore i loan p.slots[i]!.ty
          let release := {line with content := [restoreName op, p.slots[i]!.name, p.slots[loan.root]!.name]}
          (ops.size,ops.push (.step op pc pc),lines.push release)

@[inline] def Plan.insert (p : Plan) (d : Proc) (pc : Nat) (ins : Instr)
    (ops : Array Instr) (lines : Array Line) : Array Instr × Array Line :=
  let u := p.info[pc]!
  match ins with
  | .step op yes no =>
    let (a,body,source) := p.edge d pc yes u.yes ops lines
    let (b,body,source) := if p.canRefuse op then p.edge d pc no u.no body source
      else if yes != no && p.first.contains pc then (no,body,source)
      else (a,body,source)
    (body.set! pc (.step op a b),source)
  | _ => (ops,lines)

def Plan.apply (p : Plan) (d : Proc) (code : Array Instr) : Proc × Array Instr := Id.run do
  let mut ops := code
  let mut lines := d.body
  for h : pc in [:code.size] do
    let result := p.insert d pc code[pc] ops lines
    ops := result.1
    lines := result.2
  return ({d with body := lines},ops)

/-- Insert edge-local lifetime ends in the executable graph. A dead reference
    has no destructor. The checker still verifies that every surviving child
    keeps its parent, including on a refusal or backedge. -/
def elaborate (callees : Std.HashMap String Proc) (withoutErr : Std.HashSet String) (d : Proc) (code : Array Instr) : Proc × Array Instr :=
  if !d.locals.any (·.ty.isLoan) then (d,code)
  else (plan callees withoutErr d code).apply d code

end Vive.Core.Check.LoanLiveness
