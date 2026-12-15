-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Requirements.Structural
import Std.Data.TreeSet.Basic
import Vive.Core.SlotUse

/-! Conservative placement of a fresh word or nominal opaque output in the
    caller's private typed storage. This is an admission analysis, not a C/Rust
    refinement theorem. HostOwning additionally checks the ABI output class.

    The selected place starts vacant, is initialized at most once on each path,
    and is never mentioned afterward. Every successful root exit is full and
    every refused root exit is vacant. After initialization, all reachable
    helpers must avoid allocator, destructor, foreign and unknown effects.
    Native controls, input slots, loans/descriptors and raw heads stay staged.

    Checked occupancy is a premise. In particular it rules out reading a vacant
    selected word through an argument of an unrelated pre-creation operation.
    Fresh typed output storage must be disjoint from the complete resident
    allocations, and opaque accesses must remain memcpy/address-only. -/
namespace Vive.Core.OutputPlacement

open SlotUse (argUses disjoint)

private structure State where
  pc : Nat
  full : Bool

/-- Each instruction can be visited once vacant and once full. -/
private def State.index (s : State) := 2 * s.pc + s.full.toNat

private structure Exits where
  yes : List Bool := []
  no : List Bool := []

private def Exits.add (e : Exits) (ok full : Bool) : Exits :=
  if ok then { e with yes := (full :: e.yes).eraseDups }
  else { e with no := (full :: e.no).eraseDups }

private structure Key where
  name : String
  selected : Option Nat
  initial : Bool
  deriving BEq, Hashable

/-- The complete dependency set includes the summarized procedure itself. -/
private structure Summary where
  exits : Exits
  dependencies : Std.TreeSet String

/-- Only membership is observable. Insert the smaller set into the larger tree. -/
def mergeDependencies (left right : Std.TreeSet String) : Std.TreeSet String :=
  if left.size < right.size then right.insertMany left else left.insertMany right

private structure Search where
  remaining : Nat
  cache : Std.HashMap Key Summary := {}
  deriving Inhabited

/-- Failure must retain the root's remaining budget and completed summaries. -/
private abbrev Analysis (α : Type) := OptionT (StateM Search) α

private def ofOption (value : Option α) : Analysis α := OptionT.mk (pure value)

/-- Charge before every call entry and dequeue, even a cached or seen one. -/
private def spend : Analysis Unit := OptionT.mk do
  let state ← get
  if state.remaining == 0 then return none
  set { state with remaining := state.remaining - 1 }
  return some ()

/-- Recognized full-slot initializers. The checker supplies destination vacancy;
    refusal leaves that destination vacant. No partial opaque value is produced. -/
private def creates (i : Nat) : Op → Bool
  | .set d a => d == i && !argUses i a
  | .scalar d (.copy s) | .scalar d (.project s _) => d == i && s != i
  | .bin _ d a b => d == i && !argUses i a && !argUses i b
  | .select _ d a b c e => d == i && !argUses i a && !argUses i b && !argUses i c && !argUses i e
  | .divmod q r a b => (q == i || r == i) && q != r && !argUses i a && !argUses i b
  | .move s d | .take s d | .compactNext s d | .compactNextBack s d => d == i && s != i
  | .stake s a d => d == i && s != i && !argUses i a
  | .len d s | .capacity d s | .slen d s | .scap d s => d == i && s != i
  | .equalViews d a b => d == i && a != i && b != i
  | .load d s a | .byteLoad d s a _ => d == i && s != i && !argUses i a
  | _ => false

private def disposalObserves (d : Proc) (i : Nat) : Bool :=
  match d.slots[i]? with
  | some s => match s.ty with
    | .word | .octet | .fp _ | .span | .bytes | .mutbytes | .packedBytes .. | .ref _ | .slice _ => false
    | _ => true
  | none => true

/-- Allocation, mutation with external effects and observable disposal are allowed
    only while the host result is vacant. Unmodeled operations cannot be placed. -/
private def permits (d : Proc) (full : Bool) : Op → Bool
  | .alloc .. | .fromWords .. | .init .. | .reserve .. | .shrinkTo .. | .put ..
  | .releaseEmpty .. | .sinit .. | .byteStore .. => !full
  | .drop i => !full || !disposalObserves d i
  | .boolEq .. | .host .. | .bin .. | .cmp .. | .set .. | .divmod .. | .select .. | .lookup ..
  | .scalar _ (.copy _) | .scalar _ (.project ..)
  | .clear .. | .move .. | .borrow .. | .borrowCell ..
  | .len .. | .capacity .. | .take .. | .compactClose .. | .compactNext .. | .compactNextBack ..
  | .compactKeep .. | .compactLast .. | .slen .. | .scap .. | .pack .. | .unpack .. | .store ..
  | .load .. | .byteLoad .. | .octetLoad .. | .octetFind .. | .openSpan .. | .openSlice ..
  | .equalViews .. | .exchange .. | .swap .. | .copyWithin .. | .smoveWithin .. | .srotate ..
  | .extendWithin .. | .reverseRange .. | .fillRange .. | .copyFromSlice .. | .appendSlice .. | .shas ..
  | .sput .. | .stake .. | .smove .. => true
  | _ => false

/-- A refused primitive always preserves fullness. On success, only a
    recognized initializer may touch the selected place, and only once. -/
private def success? (d : Proc) (selected : Option Nat) (full : Bool) (op : Op) : Option Bool := do
  -- Opening a compact cursor cannot fill a word or opaque output. Occupancy
  -- rules out reading a vacant output as the optional starting index.
  if op matches .compactOpen .. then
    guard (!full)
    return false
  guard (permits d full op)
  let some i := selected | return full
  if disjoint i op then return full
  guard (!full && creates i op)
  return true

private def windowUses (i : Nat) (w : CallWindow) : Bool :=
  argUses i w.start || argUses i w.count

/-- Only complete successes are cached, scoped to this exact Checked program.
    The selected index is a callee formal, not the original root argument.
    Recursion is refused before cache lookup; a cached subtree also cannot
    contain any active ancestor. Failed/exhausted analyses install nothing. -/
private partial def analyze (lookup : String → Option CheckedProc) (stack : List String) (proc : CheckedProc)
    (selected : Option Nat) (initial : Bool) : Analysis Summary := do
  spend
  let name := proc.decl.name
  if stack.contains name then failure
  let key : Key := ⟨name, selected, initial⟩
  let search ← OptionT.lift (get : StateM Search Search)
  if let some cached := search.cache[key]? then
    if stack.any cached.dependencies.contains then failure
    return cached
  if proc.decl.nativeLeaf.isSome || !proc.decl.params.isEmpty then failure
  if let some i := selected then
    let slot ← ofOption proc.decl.args[i]?
    if initial || slot.live || slot.origins.isSome then failure
  let stack := name :: stack
  let mut pending : List State := [⟨0, initial⟩]
  let mut seen := Array.replicate (2 * proc.code.size) false
  let mut exits : Exits := {}
  let mut dependencies : Std.TreeSet String := {name}
  while true do
    let state :: tail := pending | break
    pending := tail
    spend
    let instruction ← ofOption proc.code[state.pc]?
    if seen[state.index]! then continue
    seen := seen.set! state.index true
    match instruction with
    | .ret ok => exits := exits.add ok state.full
    | .fault => failure
    | .jump next => pending := ⟨next, state.full⟩ :: pending
    | .step (.call target _ args windows) yes no =>
      let callee ← ofOption (lookup target)
      if args.length != callee.decl.args.length then failure
      let mut position : Option Nat := none
      if let some i := selected then
        if args.count i > 1 || windows.any (windowUses i) then failure
        if let some j := args.idxOf? i then
          if state.full then failure
          let actual ← ofOption proc.decl.args[i]?
          let formal ← ofOption callee.decl.args[j]?
          if actual.ty != formal.ty || formal.live then failure
          position := some j
      let summary ← analyze lookup stack callee position state.full
      dependencies := mergeDependencies dependencies summary.dependencies
      for full in summary.exits.yes do pending := ⟨yes, full⟩ :: pending
      for full in summary.exits.no do pending := ⟨no, full⟩ :: pending
      -- A failed call-window guard has no callee effects.
      if !windows.isEmpty then pending := ⟨no, state.full⟩ :: pending
    | .step op yes no =>
      let full ← ofOption (success? proc.decl selected state.full op)
      pending := ⟨yes, full⟩ :: pending
      if op.canTakeFailure then pending := ⟨no, state.full⟩ :: pending
  let summary : Summary := ⟨exits, dependencies⟩
  OptionT.lift <| modify fun state => { state with cache := state.cache.insert key summary }
  return summary

/-- Charge all successors, including duplicate enqueues. A call adds a
    nested entry, both fullnesses on both exits and an optional window refusal. -/
private def stepWork : Instr → Nat
  | .ret _ | .fault => 0
  | .jump _ => 1
  | .step (.call _ _ _ windows) _ _ => 1 + 2 * 2 + if windows.isEmpty then 0 else 1
  | .step op _ _ => if op.canTakeFailure then 2 else 1

/-- Entry, initial dequeue and at most two visits per instruction. -/
private def contextWork (proc : CheckedProc) : Nat :=
  2 + 2 * proc.code.foldl (fun total ins => total + stepWork ins) 0

/-- There are two incoming fullnesses for each formal-or-none key. Successful
    contexts are computed once; an unsuccessful context aborts its candidate.
    The root argument count bounds candidate attempts, including repeated
    uncached failing paths. Budget/cache are shared across all those attempts. -/
private def workBudget (p : Checked) (root : CheckedProc) : Nat :=
  root.decl.args.length * p.procs.foldl (fun total proc =>
    total + 2 * (proc.decl.args.length + 1) * contextWork proc) 0

/-- Select only fresh success-only word or nominal host outputs. The root must
    still filter the actual ABI caller to wordOutput/hostOutput and use this only
    in its private typed head. An absent certificate preserves staged lowering. -/
private def choose (p : Checked) (proc : CheckedProc) : StateM Search (List Nat) := do
  let names := deferredIndex fun _ => p.proceduresByName
  proc.decl.args.zipIdx.filterMapM fun (slot, i) => do
    unless proc.decl.isFreshSuccessResult slot do return none
    if slot.ty != .word && (slot.ty.hostOwnedBinding p.records).isNone then return none
    let some summary ← (analyze (names.get[·]?) [] proc (some i) false).run | return none
    let exits := summary.exits
    return if exits.yes.contains true && !exits.yes.contains false && !exits.no.contains true then some i else none

/-- An explicit smaller cap can only remove placements by restoring staging.
    This entry supports bounded counterexample replay; it changes no host ABI.
    No failure rolls state back or accepts a partially accumulated summary. -/
def selectWithBudget (p : Checked) (entry : String) (budget : Nat) : List Nat :=
  match p.findProc? entry with
  | none => []
  | some root => ((choose p root).run {remaining := budget}).1

/-- Normal export derives its budget from the checked graph. -/
def select (p : Checked) (entry : String) : List Nat :=
  match p.findProc? entry with
  | none => []
  | some root => ((choose p root).run {remaining := workBudget p root}).1

end Vive.Core.OutputPlacement
