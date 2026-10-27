import Std.Data.TreeSet.Basic
import Vive.Values.IR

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
namespace Vive.Values.OutputPlacement

private structure State where
  pc : Nat
  full : Bool
  deriving BEq, Inhabited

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
  deriving BEq

/-- The complete dependency set includes the summarized procedure itself. -/
private structure Summary where
  exits : Exits
  dependencies : Std.TreeSet String

/-- Only membership is observable. Insert the smaller set into the larger tree. -/
def mergeDependencies (left right : Std.TreeSet String) : Std.TreeSet String :=
  if left.size < right.size then right.insertMany left.toList else left.insertMany right.toList

private structure Cached where
  key : Key
  summary : Summary

private structure Search where
  remaining : Nat
  cache : List Cached := []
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

private def argUses (i : Nat) : Arg → Bool
  | .reg j => i == j
  | .lit _ => false

/-- Every slot mentioned by the supported primitive, including read operands.
    Unknown operations are rejected rather than treated as non-writing. -/
private def mentions (i : Nat) : Op → Option Bool
  | .set d a => some (d == i || argUses i a)
  | .divmod q r a b => some (q == i || r == i || argUses i a || argUses i b)
  | .select _ d a b c e => some (d == i || argUses i a || argUses i b || argUses i c || argUses i e)
  | .lookup d _ | .drop d => some (d == i)
  | .move a b | .borrowLocal a b | .borrowField a b _ | .readRef a b
  | .len a b | .capacity a b | .take a b | .put a b
  | .compactClose a b | .compactNext a b | .compactNextBack a b
  | .compactKeep a b | .compactLast a b | .slen a b | .scap a b => some (a == i || b == i)
  | .pack d fields | .unpack d fields => some (d == i || fields.contains i)
  | .alloc d a | .init d a | .reserve d a | .sinit d a => some (d == i || argUses i a)
  | .fromWords d values => some (d == i || values.any (argUses i))
  | .store d a b | .byteStore d a b _ => some (d == i || argUses i a || argUses i b)
  | .load d s a | .byteLoad d s a _ | .borrowCell d s a => some (d == i || s == i || argUses i a)
  | .openSpan d s a b | .openSlice d s a b => some (d == i || s == i || argUses i a || argUses i b)
  | .exchange s a e => some (s == i || e == i || argUses i a)
  | .swap s a b => some (s == i || argUses i a || argUses i b)
  | .releaseEmpty s => some (s == i)
  | .shas s a => some (s == i || argUses i a)
  | .sput s a e | .stake s a e => some (s == i || e == i || argUses i a)
  | .smove s a t b => some (s == i || t == i || argUses i a || argUses i b)
  | _ => none

/-- Recognized full-slot initializers. The checker supplies destination vacancy;
    refusal leaves that destination vacant. No partial opaque value is produced. -/
private def creates (i : Nat) : Op → Bool
  | .set d a => d == i && !argUses i a
  | .bin _ d a b => d == i && !argUses i a && !argUses i b
  | .select _ d a b c e => d == i && !argUses i a && !argUses i b && !argUses i c && !argUses i e
  | .divmod q r a b => (q == i || r == i) && q != r && !argUses i a && !argUses i b
  | .move s d | .take s d | .compactNext s d | .compactNextBack s d => d == i && s != i
  | .stake s a d => d == i && s != i && !argUses i a
  | .len d s | .capacity d s | .slen d s | .scap d s | .readRef d s => d == i && s != i
  | .load d s a | .byteLoad d s a _ => d == i && s != i && !argUses i a
  | _ => false

private def disposalObserves (d : Proc) (i : Nat) : Bool :=
  match d.slots[i]? with
  | some s => match s.ty with
    | .word | .fp _ | .span | .bytes | .mutbytes | .ref _ | .slice _ => false
    | _ => true
  | none => true

/-- This deliberately excludes even a possibly-empty owning disposal/release.
    The certificate does not infer that allocator/drop observers are harmless. -/
private def observes (d : Proc) : Op → Bool
  | .alloc .. | .fromWords .. | .init .. | .reserve .. | .put ..
  | .releaseEmpty .. | .sinit .. | .byteStore .. => true
  | .drop i => disposalObserves d i
  | _ => false

/-- bin/cmp have different arities and are kept outside the shared footprint
    clauses; all other supported operations use the table above. -/
private def footprint (i : Nat) : Op → Option Bool
  | .bin _ d a b => some (d == i || argUses i a || argUses i b)
  | .cmp _ a b => some (argUses i a || argUses i b)
  | op => mentions i op

private def known (op : Op) : Bool := (footprint 0 op).isSome

private def windowUses (i : Nat) (w : CallWindow) : Bool :=
  argUses i w.start || argUses i w.count

/-- Only complete successes are cached, scoped to this exact Checked program.
    The selected index is a callee formal, not the original root argument.
    Recursion is refused before cache lookup; a cached subtree also cannot
    contain any active ancestor. Failed/exhausted analyses install nothing. -/
private partial def analyze (p : Checked) (stack : List String) (name : String)
    (selected : Option Nat) (initial : Bool) : Analysis Summary := do
  spend
  if stack.contains name then failure
  let key : Key := ⟨name, selected, initial⟩
  let search ← OptionT.lift (get : StateM Search Search)
  if let some cached := search.cache.find? (·.key == key) then
    if stack.any cached.summary.dependencies.contains then failure
    return cached.summary
  let proc ← ofOption <| p.procs.find? (·.decl.name == name)
  if proc.decl.foreignSymbol.isSome || !proc.decl.params.isEmpty then failure
  if let some i := selected then
    let slot ← ofOption proc.decl.args[i]?
    if initial || slot.live || slot.loanFrom.isSome then failure
  let stack := name :: stack
  let mut pending : List State := [⟨0, initial⟩]
  let mut seen : List State := []
  let mut exits : Exits := {}
  let mut dependencies : Std.TreeSet String := {name}
  while !pending.isEmpty do
    spend
    let state := pending.head!
    pending := pending.tail
    if seen.contains state then continue
    seen := state :: seen
    let instruction ← ofOption proc.code[state.pc]?
    match instruction with
    | .ret ok => exits := exits.add ok state.full
    | .fault => failure
    | .jump next => pending := ⟨next, state.full⟩ :: pending
    | .step (.call target _ args windows) yes no =>
      let callee ← ofOption <| p.procs.find? (·.decl.name == target)
      if args.length != callee.decl.args.length then failure
      let mut position : Option Nat := none
      if let some i := selected then
        if args.count i > 1 || windows.any (windowUses i) then failure
        if args.contains i then
          if state.full then failure
          let j := args.idxOf i
          let actual ← ofOption proc.decl.slots[i]?
          let formal ← ofOption callee.decl.args[j]?
          if actual.ty != formal.ty || formal.live then failure
          position := some j
      let summary ← analyze p stack target position state.full
      dependencies := mergeDependencies dependencies summary.dependencies
      for full in summary.exits.yes do pending := ⟨yes, full⟩ :: pending
      for full in summary.exits.no do pending := ⟨no, full⟩ :: pending
      -- A failed call-window guard has no callee effects.
      if !windows.isEmpty then pending := ⟨no, state.full⟩ :: pending
    | .step op yes no =>
      -- The positioned and zero-start compactOpen versions have different
      -- arities. Neither can create a word/opaque destination. Its index cannot
      -- read the selected vacant word in a checked graph. Do not admit it after
      -- creation, where a selected word could become an index operand.
      if op matches .compactOpen .. then
        if state.full then failure
        pending := ⟨yes, false⟩ :: pending
        if op.canTakeFailure then pending := ⟨no, false⟩ :: pending
      else
        if !known op then failure
        let used := selected.any (fun i => (footprint i op).getD true)
        if state.full then
          if used || observes proc.decl op then failure
          pending := ⟨yes, true⟩ :: pending
          if op.canTakeFailure then pending := ⟨no, true⟩ :: pending
        else if used then
          unless selected.any (fun i => creates i op) do failure
          pending := ⟨yes, true⟩ :: pending
          if op.canTakeFailure then pending := ⟨no, false⟩ :: pending
        else
          pending := ⟨yes, false⟩ :: pending
          if op.canTakeFailure then pending := ⟨no, false⟩ :: pending
  let summary : Summary := ⟨exits, dependencies⟩
  OptionT.lift <| modify fun state => { state with cache := ⟨key, summary⟩ :: state.cache }
  return summary

/-- One state can enqueue at most both fullnesses on both call outcomes, plus
    an unchanged refusal for a call-window guard. Other primitives have at most
    two successors. These are graph/state bounds, not workload thresholds. -/
private def successorBound : Instr → Nat
  | .ret _ | .fault => 0
  | .jump _ => 1
  | .step (.call _ _ _ windows) _ _ => 2 * 2 + if windows.isEmpty then 0 else 1
  | .step op _ _ => if op.canTakeFailure then 2 else 1

/-- Entry + initial pending state + at most two visits per instruction. Nested
    call entries are charged even on cache hits. Duplicate enqueues are counted
    because each processed state contributes its complete successor bound. -/
private def contextWork (proc : CheckedProc) : Nat :=
  let pushes := proc.code.toList.foldl (fun total ins => total + successorBound ins) 0
  let calls := proc.code.toList.foldl (fun total ins =>
    match ins with | .step (.call ..) _ _ => total + 1 | _ => total) 0
  1 + (1 + 2 * pushes) + 2 * calls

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
private def choose (p : Checked) (entry : String) : StateM Search (List Nat) := do
  let some proc := p.procs.find? (·.decl.name == entry) | return []
  let mut selected := []
  for (slot, i) in proc.decl.args.zipIdx do
    if slot.live || !proc.decl.liveOnExit true slot || proc.decl.liveOnExit false slot then continue
    if slot.ty != .word && (slot.ty.hostOwnedBinding p.records).isNone then continue
    let some summary ← (analyze p [] entry (some i) false).run | continue
    let exits := summary.exits
    if exits.yes.contains true && !exits.yes.contains false && !exits.no.contains true then
      selected := selected ++ [i]
  return selected

/-- An explicit smaller cap can only remove placements by restoring staging.
    This entry supports bounded counterexample replay; it changes no host ABI.
    No failure rolls state back or accepts a partially accumulated summary. -/
def selectWithBudget (p : Checked) (entry : String) (budget : Nat) : List Nat :=
  ((choose p entry).run { remaining := budget }).1

/-- Normal export uses a finite budget derived from this immutable graph. It
    retains all v1 checks; absent/exhausted certificates preserve staging. -/
def select (p : Checked) (entry : String) : List Nat :=
  match p.procs.find? (·.decl.name == entry) with
  | none => []
  | some root => selectWithBudget p entry (workBudget p root)

end Vive.Values.OutputPlacement
