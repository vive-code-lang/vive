-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Optimize.Loops.Info
import Vive.Core.Optimize.Loops.Lanes.Traversal

/-! A group of independent folds. The sample coordinate advances once per
    backedge. Each vector lane keeps one stream's carried scalar for the
    entire loop, in source arithmetic order. -/
namespace Vive.Core.Loops.StreamFold
open Lanes

/-- An operand keeps all its bits at or above a threshold, and selected bits below it. -/
structure InputMask where
  mask : UInt64
  limit : UInt64
  keep : UInt64
  deriving Inhabited, Repr, BEq

/-- If every exponent bit is present, the filter leaves its operand
    unchanged. This includes both infinities and every NaN encoding. -/
theorem special_passes_mask (raw mask limit exponent : UInt64)
    (special : raw &&& exponent = exponent) (bound : limit ≤ mask &&& exponent) :
    limit ≤ raw &&& mask := by
  rw [← special, ← UInt64.and_assoc, UInt64.and_comm mask raw] at bound
  exact UInt64.le_trans bound UInt64.and_le_left

theorem cleared_fits (raw mask cap : UInt64) (fits : raw ≤ cap) :
    raw &&& mask ≤ cap := UInt64.le_trans UInt64.and_le_left fits

theorem masked_selection (raw keep : UInt64) (clear : Bool) :
    raw &&& ((if clear then 0 else ~~~(0 : UInt64)) ||| keep) =
      (if clear then raw &&& keep else raw) := by cases clear <;> simp

private def maskedInput? (body : Body) (p : IEEE.Precision) (v : Value) : Option (Value × Option InputMask) := do
  let .term i := v | none
  let ⟨_,x,mask,limit,.literal keep⟩ ← body.lowerMask? i | none
  guard (mask.toNat < 2^p.width && keep.toNat < 2^p.width)
  -- A NaN must remain a NaN to preserve the final exceptional-group replay.
  let exponent : UInt64 := if p == .binary32 then 0x7f800000 else 0x7ff0000000000000
  guard (limit <= (mask &&& exponent))
  return (x,some ⟨mask,limit,keep⟩)

def operand (body : Body) (p : IEEE.Precision) (v : Value) : Value × Option InputMask :=
  (maskedInput? body p v).getD (v,none)

private structure Cell where
  address : Nat × Nat
  precision : IEEE.Precision
  deriving Inhabited, Repr

/-- Extend the checked frame with one home for each fixed cell of a local array. -/
private structure Homes where
  slots : Array Slot
  arity : Nat
  cells : Array Cell
  lookup : Std.HashMap (Nat × Nat) Nat

private def localHomes (p : CheckedProc) (region : Region) : Homes := Id.run do
  let slots := p.decl.slots.toArray
  let arity := p.decl.args.length
  let mut cells : Array Cell := #[]
  let mut lookup : Std.HashMap (Nat × Nat) Nat := {}
  for pc in region.members do
    let .step (.borrowCell _ root (.lit k)) _ _ := p.code[pc]! | continue
    if root < arity then continue
    let .array count (.fp prec) := slots[root]!.ty | continue
    if k.toNat >= count || slots[root]!.placeHome.isSome || !p.occupiedAt region.header root then continue
    let key := (root,k.toNat)
    if !lookup.contains key then
      lookup := lookup.insert key (slots.size + cells.size)
      cells := cells.push ⟨key,prec⟩
  return ⟨slots,arity,cells,lookup⟩

private def Homes.cell? (h : Homes) (i : Nat) : Option Cell :=
  if i < h.slots.size then none else h.cells[i - h.slots.size]?

private def Homes.ty? (h : Homes) (i : Nat) : Option Ty :=
  if i < h.slots.size then some h.slots[i]!.ty
  else (h.cell? i).map fun c => .fp c.precision

/-- A cell borrow holds its identity until projection. An exchange can
    change its value between the borrow and the projection. -/
private def Homes.effect (h : Homes) (lap : Lap) : Op → Option Lap
  | .borrowCell dst root (.lit index) => do
    let i ← h.lookup[(root,index.toNat)]?
    return lap.bind dst (some (.input i))
  | .scalar d (.project ref path) => do
    guard (path.indirect && path.fieldsRev.isEmpty)
    let .input i ← lap.frame[ref]?.join | none
    guard (h.cell? i).isSome
    return lap.bind d (← lap.frame[i]?)
  | .drop d => do
    let .input i ← lap.frame[d]?.join | none
    guard (h.cell? i).isSome
    return lap.bind d none
  | .exchange root (.lit index) value => do
    let i ← h.lookup[(root,index.toNat)]?
    return (lap.bind value lap.frame[i]!).bind i lap.frame[value]!
  | _ => none

structure Stream where
  state : Nat
  cell : Option (Nat × Nat)
  result : Nat
  span : Lanes.Span
  left : Option InputMask
  right : Option InputMask
  deriving Inhabited, Repr

/-- The carried home consumes one sample on the right of the
    original binary operation. Its result flows back to the same home. -/
def Stream.follows (s : Stream) (lap : Lap) (p : IEEE.Precision) (op : IEEE.Binary) : Prop :=
  lap.frame[s.state]?.join = some (.term s.result) ∧ ∃ sample x y,
    lap.body.terms[s.result]? = some (.scalar (.binary p op x y)) ∧
    operand lap.body p x = (.input s.state,s.left) ∧
    operand lap.body p y = (.term sample,s.right) ∧
    lap.body.terms[sample]? = some (.read s.span)

/-- Every complete sample group is inside each fitted input view. -/
theorem group_fits {first count stop bytes size : Nat} (size_pos : 0 < size)
    (fits : stop ≤ bytes / size) (group : first + count ≤ stop) :
    first * size + count * size ≤ bytes := by
  rw [← Nat.add_mul]
  exact (Nat.le_div_iff_mul_le size_pos).mp (Nat.le_trans group fits)

theorem offset_group_fits {offset first count stop bytes size : Nat} (size_pos : 0 < size)
    (start : offset ≤ bytes) (fits : stop ≤ (bytes - offset) / size) (group : first + count ≤ stop) :
    offset + first * size + count * size ≤ bytes := by
  have h := group_fits size_pos fits group
  omega

/-- Projecting a vector fold gives the original sequence of binary updates
    in one carried slot. No algebraic law on the operator is required. -/
theorem lane_order {α β : Type} (update : α → β → α) (columns : List (Nat → β)) (seed : Nat → α) (i : Nat) :
    (columns.foldl (fun acc col j => update (acc j) (col j)) seed) i =
      columns.foldl (fun acc col => update acc (col i)) (seed i) := by
  induction columns generalizing seed with
  | nil => rfl
  | cons col tail ih => exact ih (fun j => update (seed j) (col j))

/-- A run of complete positive-zero samples leaves a positive-zero seed
    unchanged. The first uncovered column starts the ordinary fold. -/
theorem positive_zero_prefix (p : IEEE.Precision) (n : Nat) (rest : List (IEEE.Raw p)) :
    ((List.replicate n (IEEE.zero p false)) ++ rest).foldl (IEEE.add p) (IEEE.zero p false) =
      rest.foldl (IEEE.add p) (IEEE.zero p false) := by
  have neutral : IEEE.add p (IEEE.zero p false) (IEEE.zero p false) = IEEE.zero p false := by
    cases p <;> decide
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, neutral, ih]

private theorem sameOp {a b : IEEE.Binary} (h : a.symbol = b.symbol) : a = b := by
  cases a <;> cases b <;> simp [IEEE.Binary.symbol] at *

private def stream? (lap : Lap) (p : IEEE.Precision) (op : IEEE.Binary) (slot : Nat) (origin : Option (Nat × Nat)) :
    Option {s : Stream // s.follows lap p op} := do
  match home : lap.frame[slot]?.join with
  | some (.term result) =>
    match calcAt : lap.body.terms[result]? with
    | some (.scalar (.binary q fn x y)) =>
      match lhs : operand lap.body p x, rhs : operand lap.body p y with
      | (.input current,left), (.term sample,right) =>
        if eq : p = q ∧ op.symbol = fn.symbol ∧ slot = current then
          match readAt : lap.body.terms[sample]? with
          | some (.read span) =>
            let layout := if p == .binary32 then ByteLayout.u32le else .u64le
            guard (span.layout == layout && span.contiguous && span.base.isNone)
            have operation := sameOp eq.2.1
            return ⟨⟨slot,origin,result,span,left,right⟩,home,sample,x,y,
                by rw [eq.1, operation]; exact calcAt, by rw [eq.2.2]; exact lhs,rhs,readAt⟩
          | _ => none
        else none
      | _, _ => none
    | _ => none
  | _ => none

private def mayUpdate : Op → Bool
  | .scalar _ (.binary ..) | .call .. => true
  | _ => false

/-- A binary32 home and every masked version of it fit the word
    accepted by a binary32 bit constructor. -/
private def fitsOperand (body : Body) (homes : Homes) (test : Test) : Bool := Id.run do
  let ⟨.le, v, .literal limit, true⟩ := test | return false
  if limit < 0xffffffff then return false
  let (.input i, _) := operand body .binary32 v | return false
  return homes.ty? i == some (.fp .binary32)

private def trace? (homes : Homes) (effects : EffectPlan) (proc : CheckedProc) (region : Region)
    (first index : Nat) (limit : Arg) : Option (Lap × Lap) := do
  let header := region.header
  let start := Lap.enter proc header homes.slots #[index] [] region.size
  let state := homes.cells.mapIdx fun i _ => some (Value.input (homes.slots.size + i))
  let start := { start with frame := start.frame ++ state }
  let interpret := if homes.cells.isEmpty then none else some homes.effect
  let (lap,decision,choices) ← start.run? effects proc homes.slots
    region.contains region.size header first none interpret
  guard (decision.isEmpty && choices.choices.isEmpty && !choices.fitsPresence)
  let body := lap.body
  guard (body.stores.isEmpty && body.windows.isEmpty)
  let bounds := Thunk.mk fun _ => body.upperBounds body.fittedSpans
  guard (body.tests.all fun t => t.fittedMap body bounds.get || fitsOperand body homes t)
  guard (body.reads.all (·.cursor == index))
  guard (body.terms.all fun t => t matches .read _ | .scalar (.binary ..) | .binary .. | .select ..)
  let .term inc ← lap.frame[index]! | none
  let .binary .add (.input prev) (.literal 1) ← body.terms[inc]? | none
  guard (prev == index)
  if let .reg i := limit then guard (start.frame[i]! == lap.frame[i]!)
  return (start,lap)

structure Plan (effects : EffectPlan) (proc : CheckedProc) (region : Region) where
  index : Nat
  limit : Arg
  first : Nat
  finish : Nat
  headerAt : proc.code[region.header]? = some (.step (.cmp .lt (.reg index) limit) first finish)
  precision : IEEE.Precision
  op : IEEE.Binary
  ambient : Bool
  streams : Array Stream
  source : ∃ start lap, trace? (localHomes proc region) effects proc region first index limit = some (start,lap) ∧
    ∀ s ∈ streams, s.follows lap precision op

-- For scheduling, follow sole inputs through the initial cell's
-- conversions. The runtime checks the accumulator bits themselves.
private def firstCell? (proc : CheckedProc) : Nat → SSA.Value → Option (Nat × ByteLayout)
  | fuel+1, .result pc _ true => do
    let site ← proc.graph.sites[pc]?
    if let .step (.byteLoad _ view (.lit 0) layout) .. := site.lower then
      return (view,layout)
    let [(input,_)] := site.homes | none
    firstCell? proc fuel input
  | _,_ => none

/-- Identify streams seeded by their own first cells. This selects the
    prefix scan for sparse rows. The scan itself checks all live seed bits. -/
def Plan.startsAtFirstCells (p : Plan effects proc region) : Bool :=
  !region.entries.isEmpty && region.entries.all fun entry =>
    let edges := Std.HashMap.ofList entry.arguments
    let initial := fun slot => (proc.graph.valueAt? region.header slot).bind fun v => edges[v]?
    initial p.index == some (.literal 1) && p.streams.all fun s =>
      s.cell.isNone && s.span.offset == 0 &&
        (initial s.state).bind (firstCell? proc proc.graph.sites.size) == some (s.span.view,s.span.layout)

private def collects? (homes : Homes) (index : Nat) (start lap : Lap)
    (p : IEEE.Precision) (op : IEEE.Binary) :
    Option {ss : Array Stream // ∀ s ∈ ss, s.follows lap p op} := do
  let body := lap.body
  let mut bindings := #[]
  for slot in [:start.frame.size] do
    if start.frame[slot]!.isNone || slot == index || start.frame[slot]! == lap.frame[slot]! then continue
    guard (homes.ty? slot == some (.fp p))
    let origin := (homes.cell? slot).map (·.address)
    bindings := bindings.push (← stream? lap p op slot origin)
  let found := bindings
  let streams := found.map Subtype.val
  guard (streams.size >= 2)
  -- A parameter span cannot refer to a procedure-local array.
  guard (homes.cells.isEmpty || streams.all fun s => s.span.view < homes.arity)
  let first := streams[0]!
  guard (streams.all fun s => s.left == first.left && s.right == first.right)
  -- Each stream reads whole cells at the shared index. Index them
  -- once to account for every checked read and arithmetic effect.
  let mut sources : Std.HashMap (Nat × Nat) Lanes.Span := {}
  let mut results : Std.HashSet Nat := {}
  for s in streams do
    sources := sources.insert (s.span.view,s.span.offset) s.span
    results := results.insert s.result
  guard (body.reads.all fun r => sources[(r.view,r.offset)]? == some r)
  for i in [:body.terms.size] do
    if body.terms[i]!.changesFPStatus then guard (results.contains i)
  return ⟨streams,by
    intro s member
    obtain ⟨v,_,rfl⟩ := Array.mem_map.mp member
    exact v.property⟩

/-- Reuse the lane interpreter to follow an entire counted lap. Its byte
    bounds must imply every checked exit. Apart from the index, each live
    modification is one update with a position in one contiguous stream. -/
def select? (effects : EffectPlan) (proc : CheckedProc) (region : Region) : Option (Plan effects proc region) := do
  let header := region.header
  guard (region.children.isEmpty)
  match atHead : proc.code[header]? with
  | some (.step (.cmp .lt (.reg index) limit) first finish) =>
    guard (region.contains first && !region.contains finish)
    guard (region.members.any fun pc => match proc.code[pc]! with
      | .step op .. => mayUpdate op
      | _ => false)
    let homes := localHomes proc region
    match traced : trace? homes effects proc region first index limit with
    | none => none
    | some (start,lap) =>
      let (precision,op) ← lap.body.terms.findSome? fun
        | .scalar (.binary p fn ..) => some (p,fn)
        | _ => none
      let found ← collects? homes index start lap precision op
      return ⟨index,limit,first,finish,atHead,precision,op,lap.body.ambient,found.val,⟨start,lap,traced,found.property⟩⟩
  | _ => none

end Vive.Core.Loops.StreamFold
