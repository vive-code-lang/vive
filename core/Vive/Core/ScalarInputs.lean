import Vive.Core.FieldProjection
import Vive.Core.Check.BankEffects
import Vive.Core.IR.SlotCounts
import Vive.Core.SourceScope
import Vive.Core.ScalarInputs.Uses
import Vive.Core.ScalarInputs.WordActual
import Vive.Core.StorageInputs
import Vive.Core.ValueInputs

namespace Vive.Core.ScalarInputs

/-- Callable language-level permission also covers scalars carried in an
    address ABI. A published worker owns the evidence for its formals. -/
def acceptsReadOnly (p : Checked) (target : CheckedProc) (i : Nat)
    (ctx := Forwarding.direct p) : Bool := Id.run do
  if let some (.linked w) := target.decl.nativeLeaf then return w.readOnly.contains i
  if target.decl.nativeLeaf.isSome then return Foreign.retainedInput target.decl i
  if preserves p target i ctx then return true
  unless ctx.linked.get do return false
  let key := (target.decl.name,i)
  let formals := forwardingPlan p key ctx
  return formals.contains key && formals.all fun pair =>
    match (ctx.find? pair.1).bind (·.decl.nativeLeaf) with
    | some (.linked w) => w.readOnly.contains pair.2
    | _ => validates p formals pair ctx

/-- On refusal, find the operation that failed the same preservation test in
    the forwarding graph. Report its location even if the write is in a helper. -/
private def writeOrigin {p : Checked} (ctx : Forwarding p) (proc : CheckedProc) (i : Nat) : String := Id.run do
  let formals := forwardingPlan p (proc.decl.name,i) ctx
  for (name,pos) in formals.reverse do
    let some worker := ctx.find? name | continue
    let some pc := worker.code.findIdx? (fun op => !permits worker.decl formals pos op) | continue
    let line := worker.decl.body[pc]!
    let input := worker.decl.args[pos]!.name
    return s!"'{line.words.head!}' at {line.location} may write '{input}' in '{worker.decl.sourceName}'."
  return s!"'{proc.decl.sourceName}' may write its entry value."

/-- Argument checks and declared-input checks see the same program. Keep
    the forwarding graph lazy and share it across both phases. -/
abbrev Requests (p : Checked) :=
  { index : Thunk Forwarded.Index // index = deferredIndex (fun _ => Forwarded.prepare p) }

/-- Share call positions when several formals need evidence or one
    formal reaches several parameters at the same call. -/
private def sharedCalls (proc : CheckedProc) (positions : List α) (position : α → Nat) : Bool :=
  match positions with
  | _ :: _ :: _ => proc.code.any (· matches .step (.call ..) ..)
  | [] => false
  | [arg] => proc.code.any fun ins =>
    match ins with
    | .step (.call _ _ args _) .. => args.count (position arg) > 1
    | _ => false

/-- Reuse call positions for multiple requests in one worker. On failure
    the ordinary checks still choose the first diagnostic and its origin. -/
private def requested {p : Checked} (ctx : Forwarding p) (cache : Requests p)
    (share : Bool) (q : CheckedProc) (i : Nat) :=
  (share && q.decl.nativeLeaf.isNone && cache.val.get.preserves p ctx (q.decl.name,i)) ||
    acceptsReadOnly p q i ctx

@[simp] private theorem requested_eq (cache : Requests p) (share) (q) (i) :
    requested (.indexed p) cache share q i =
      acceptsReadOnly p q i (.indexed p) := by
  apply Bool.eq_iff_iff.mpr
  simp only [requested,Bool.or_eq_true,Bool.and_eq_true]
  refine ⟨?_,Or.inr⟩
  rintro (⟨⟨_,none_⟩,ok⟩|ok)
  · rw [cache.property] at ok
    have yes := Forwarded.covered p q i ok
    simp [Id.run,acceptsReadOnly,Option.isNone_iff_eq_none.mp none_,yes]
  · exact ok

private def mark (size : Nat) (changed : Std.HashSet Nat) (i : Nat) :=
  if i < size then changed.insert i else changed

private def collectWrites (size : Nat) (changed : Std.HashSet Nat) : Instr → Option (Std.HashSet Nat)
  | .step op .. => (Range.writtenSlots true op).map (·.foldl (mark size) changed)
  | _ => some changed

/-- Share the ordinary preservation test across declared inputs. A known
    footprint covers both edges. Forwarded or possibly modified parameters
    still go through their original checks. -/
private def localWrites (ctx : Forwarding p) (q : CheckedProc) (size : Nat)
    (positions := readPositions q.decl) : Option (Std.HashSet Nat) :=
  if !positions.tail.isEmpty && q.decl.nativeLeaf.isNone && !q.decl.isMethod &&
      (ctx.specializations q.decl.name).isEmpty then
    q.code.foldlM (collectWrites size) {}
  else none

private theorem mark_eq (lt : i < size) (xs : List Nat) (start : Std.HashSet Nat) :
    (xs.foldl (mark size) start).contains i = (start.contains i || xs.contains i) := by
  induction xs generalizing start with
  | nil => simp
  | cons j xs ih =>
    rw [List.foldl_cons,ih]
    by_cases h : j = i
    · simp [mark,h,lt]
    · by_cases inside : j < size <;> simp [mark,Ne.symm h,beq_eq_false_iff_ne.mpr h,inside,Std.HashSet.contains_insert]

private theorem collect_eq (lt : i < size) (xs : List Instr) (start : Std.HashSet Nat) :
    (xs.foldlM (collectWrites size) start).any (!·.contains i) =
      (!start.contains i && xs.all (keeps i)) := by
  induction xs generalizing start with
  | nil => simp
  | cons ins xs ih =>
    cases ins with
    | step op yes no =>
      cases h : Range.writtenSlots true op <;>
        simp [List.foldlM_cons,collectWrites,keeps,untouched,Range.preservesSlot,h,ih,mark_eq lt,Bool.and_assoc]
    | jump _ | ret _ | fault => simp [collectWrites,keeps,ih]

private def requestedInput {p : Checked} (ctx : Forwarding p) (cache : Requests p)
    (q : CheckedProc) (args : Array Slot) (share : Thunk Bool) (writes : Option (Std.HashSet Nat)) (i : Nat) :=
  (writes.any (!·.contains i) && args[i]?.any (scalarCandidate q.decl i)) ||
    requested ctx cache share.get q i

@[simp] private theorem requestedInput_eq (cache : Requests p) q positions share i :
    requestedInput (.indexed p) cache q q.decl.args.toArray share
      (localWrites (.indexed p) q q.decl.args.length positions) i = acceptsReadOnly p q i (.indexed p) := by
  unfold requestedInput
  rw [←List.size_toArray]
  rw [requested_eq]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.or_eq_true,Bool.and_eq_true]
  refine ⟨?_,Or.inr⟩
  rintro (⟨kept,arg⟩|yes)
  · unfold localWrites at kept
    split at kept <;> try contradiction
    rename_i ordinary
    simp only [Bool.and_eq_true,Bool.not_eq_true'] at ordinary
    obtain ⟨⟨⟨_,leaf⟩,meth⟩,spec⟩ := ordinary
    have inside : i < q.decl.args.toArray.size := by
      cases hit : q.decl.args.toArray[i]? with
      | none => rw [hit] at arg; contradiction
      | some v => exact (Array.getElem?_eq_some_iff.mp hit).choose
    have live : eligible q i := by
      simpa [eligible,Option.isNone_iff_eq_none.mp leaf,meth] using arg
    rw [←Array.foldlM_toList,collect_eq inside,Array.all_toList] at kept
    have all := (Bool.and_eq_true_iff.mp kept).2
    have yes : preserves p q i (.indexed p) := by simp [preserves,spec,readOnly,live,all]
    simp [Id.run,acceptsReadOnly,Option.isNone_iff_eq_none.mp leaf,yes]
  · exact yes

/-- A batch of inspections shares procedure lookup and forwarding evidence. -/
structure Reader (p : Checked) where
  context : { ctx : Forwarding p // ctx = .indexed p } := ⟨_,rfl⟩
  cache : Requests p := ⟨_,rfl⟩

/-- The shared reader computes exactly the ordinary scalar permissions. -/
abbrev Reader.withInputs {p : Checked} (_reader : Reader p) (q : CheckedProc) (use : (Nat → Bool) → α) : α :=
  use (fun i => acceptsReadOnly p q i (.indexed p))

/-- A retained word certificate can answer every query. Compute the local
    write footprint only if the caller asks for an individual permission. -/
private def preparedInputs {p : Checked} (reader : Reader p) (q : CheckedProc) (use : (Nat → Bool) → α) : α :=
  let facts := deferredIndex fun _ =>
    let args := q.decl.args.toArray
    let share := deferredIndex fun _ =>
      let inputs := q.decl.args.zipIdx.filter fun (a,_) => a.live && a.ty.isScalar
      sharedCalls q inputs Prod.snd
    (args,share,localWrites reader.context.val q args.size)
  use fun i =>
    let (args,share,writes) := facts.get
    requestedInput reader.context.val reader.cache q args share writes i

@[csimp] private theorem withInputs_eq : @Reader.withInputs = @preparedInputs := by
  funext α p reader q use
  unfold Reader.withInputs preparedInputs
  simp only [deferredIndex,Thunk.get,List.size_toArray,reader.context.property]
  congr 1
  funext i
  exact (requestedInput_eq _ _ _ _ _).symm

/-- Ordinary logical inputs and explicit physical reads preserve scalar
    values and owned storage. A borrowed input has its own loan permissions. -/
def checkRequiredReadOnly (program : Checked) (cache : Requests program := ⟨_,rfl⟩) : Result Unit := do
  let ctx := Forwarding.indexed program
  let arenas := StorageInputs.Arenas.forLoans program
  for proc in program.procs do
    let args := proc.decl.args.toArray
    let requests := readPositions proc.decl
    let inputs := requests.filter fun i => args[i]?.any (·.ty.isScalar)
    let writes := localWrites ctx proc args.size inputs
    let share := deferredIndex fun _ => sharedCalls proc inputs id
    let storage := StorageInputs.candidates ctx proc arenas
    for i in requests do
      let some input := args[i]? |
        throw s!"{proc.decl.location}: invalid readonly input position {i}"
      unless input.live do
        throw s!"{proc.decl.location}: readonly input '{input.name}' must be live"
      StorageInputs.check ctx proc input i storage
      if input.ty.isScalar && !requestedInput ctx cache proc args share writes i then
        throw s!"{input.location.getD proc.decl.location}: input '{input.name}' requires edit. {writeOrigin ctx proc i} Declare 'edit {input.name}' to update the caller's place or 'val {input.name}' to work on a copy."

def requireReadOnly {p : Checked} (ctx : Forwarding p) (cache : Requests p)
    (target : CheckedProc) (share : Bool) (position : Nat) (actual : String) : Result Unit :=
  if requested ctx cache share target position then .ok ()
  else .error s!"{actual} requires a verified read-only scalar parameter. '{target.decl.sourceName}.{target.decl.args[position]!.name}' may write back. {writeOrigin ctx target position} Supply a distinct writable place for this argument."

def candidateCalls (caller : CheckedProc) (slotCount firstLiteral : Nat) : List (Nat × ProcInstance × List Nat) := Id.run do
  let mut calls := []
  for h : pc in [:caller.code.size] do
    if let .step (.call name types args _) .. := caller.code[pc] then
      unless allDistinct args && (slotCount == firstLiteral || args.all (· < firstLiteral)) do
        calls := (pc, ⟨name,types⟩, args) :: calls
  return calls.reverse

def candidateArguments (slots : Array Slot) (firstLiteral : Nat) (args : List Nat) :=
  withRepeatedSlots 0 args fun repeated => args.zipIdx.filter fun (slot, _) =>
    let actual := slots[slot]!
    (slot ≥ firstLiteral && FieldProjection.isActual actual.name && !actual.ty.isBorrowed) ||
      (actual.ty.isScalar && slot ≥ firstLiteral && isLiteralSlot actual.name) ||
      ((actual.ty.isScalar || actual.ty.isView) && repeated slot)

/-- Repeated positions and literals have no separate caller places available
    for writeback. Once a resolved parameter is verified, every call in this
    checked program can use that result. -/
def checkCalls (program : Checked) (sources : List Proc) (cache : Requests program := ⟨_,rfl⟩) : Result Unit := do
  let byName := deferredIndex fun _ => program.proceduresByName
  let ctx := Forwarding.indexed program byName
  let tables := deferredIndex fun _ => BankEffects.index byName.get
  let mut shared : Std.HashSet BankEffects.Formal := {}
  let mut verified : Std.HashSet Formal := {}
  for (caller, source) in program.procs.zip sources do
    let firstLiteral := source.slotCount
    let calls := candidateCalls caller caller.decl.slotCount firstLiteral
    if calls.isEmpty then continue
    let slots := (ValueInputs.bodyScope caller.decl).slots.toArray
    for (pc, inst, args) in calls do
      let selected := candidateArguments slots firstLiteral args
      if selected.isEmpty then continue
      let location := caller.decl.body[pc]!.location
      let scalar := deferredIndex fun _ =>
        let target := byName.get[inst.name]!
        requireReadOnly ctx cache target (sharedCalls target selected Prod.snd)
      for (slot, position) in selected do
        let actual := slots[slot]!
        if actual.ty.isView then
          if BankEffects.needsSelection program caller.decl inst.types then continue
          let key := (inst,position)
          if shared.contains key then continue
          let trace := BankEffects.shared program.methods tables.get key shared.contains
          let reached ← problemAt location (trace.mapError fun why =>
            s!"repeated view slot '{actual.name}' shares its auxiliary bank with {why}")
          for x in reached do shared := shared.insert x
        else if actual.ty.owns then
          let target := byName.get[inst.name]!
          unless StorageInputs.acceptsCopy ctx target position do
            throw s!"{location}: {actual.name} requires a read-only or value parameter. Supply a writable place for '{target.decl.sourceName}.{target.decl.args[position]!.name}'."
        else
          let key := (inst.name,position)
          if verified.contains key then continue
          let what := if FieldProjection.isActual actual.name then actual.name
            else if isLiteralSlot actual.name then "a word literal" else s!"repeated '{actual.name}'"
          problemAt location (scalar.get position what)
          verified := verified.insert key

def checkUses (program : Checked) (sources : List Proc) : Result Unit := do
  let cache : Requests program := ⟨_,rfl⟩
  checkCalls program sources cache
  checkRequiredReadOnly program cache

theorem checked_uses (accepted : checkUses p sources = .ok ()) :
    checkCalls p sources = .ok () ∧ checkRequiredReadOnly p = .ok () := by
  unfold checkUses at accepted
  obtain ⟨_,calls,formals⟩ := Result.bind_ok accepted
  exact ⟨calls,formals⟩

end Vive.Core.ScalarInputs
