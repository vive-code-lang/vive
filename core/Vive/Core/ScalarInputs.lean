import Vive.Core.FieldProjection
import Vive.Core.Check.BankEffects
import Vive.Core.IR.SlotCounts
import Vive.Analysis.Indexed.Array
import Vive.Core.SourceScope
import Vive.Core.ScalarInputs.Uses
import Vive.Core.ScalarInputs.WordActual
import Vive.Core.StorageInputs
import Vive.Core.ValueInputs

namespace Vive.Core.ScalarInputs

/-- Use the linked or foreign input contract before inspecting a local body. -/
abbrev acceptsWith (p : Checked) (target : CheckedProc) (i : Nat)
    (ctx : Forwarding p) (preserved : Unit → Bool) : Bool := Id.run do
  if let some (.linked w) := target.decl.nativeLeaf then return w.readOnly.contains i
  if target.decl.nativeLeaf.isSome then return Foreign.retainedInput target.decl i
  if preserved () then return true
  unless ctx.linked.get do return false
  let key := (target.decl.name,i)
  let formals := forwardingPlan p key ctx
  return formals.contains key && formals.all fun pair =>
    match (ctx.find? pair.1).bind (·.decl.nativeLeaf) with
    | some (.linked w) => w.readOnly.contains pair.2
    | _ => validates p formals pair ctx

/-- Callable language-level permission also covers scalars carried in an
    address ABI. A published worker owns the evidence for its formals. -/
def acceptsReadOnly (p : Checked) (target : CheckedProc) (i : Nat)
    (ctx := Forwarding.direct p) : Bool :=
  acceptsWith p target i ctx fun _ => preserves p target i ctx

/-- On refusal, find the operation that failed the same preservation test in
    the forwarding graph. Report its location even if the write is in a helper. -/
private def writeOrigin {p : Checked} (ctx : Forwarding p) (proc : CheckedProc) (i : Nat) : String :=
  let formals := forwardingPlan p (proc.decl.name,i) ctx
  Analysis.withMembers formals.length formals fun has => Id.run do
    for (name,pos) in formals.reverse do
      let some worker := ctx.find? name | continue
      let some pc := worker.code.findIdx? (fun op => !permitsWith (formalKeeps worker.decl) has pos op) | continue
      let line := worker.decl.body[pc]!
      let input := worker.decl.args[pos]!.name
      return s!"'{line.words.head!}' at {line.location} may write '{input}' in '{worker.decl.sourceName}'."
    return s!"'{proc.decl.sourceName}' may write its entry value."

/-- Argument checks and declared-input checks see the same program. Keep
    the forwarding graph lazy and share it across both phases. -/
abbrev Requests (p : Checked) :=
  { index : Thunk Forwarded.Index // index = deferredIndex (fun _ => Forwarded.prepare p) }

/-- Test whether a call passes an input to a worker in the batch. -/
private def sharedCalls (proc : CheckedProc) (used : String → Bool := fun _ => true) :=
  let width := proc.decl.args.length
  proc.code.any fun ins => match ins with
    | .step (.call name _ args _) .. => args.any (· < width) && used name
    | _ => false

/-- Use the same permission and refusal rule with either body check. -/
private def requested {p : Checked} (ctx : Forwarding p) (cache : Requests p)
    (share : Bool) (q : CheckedProc) (i : Nat) :=
  acceptsWith p q i ctx fun _ =>
    if share then cache.val.get.preserves p ctx q i else preserves p q i ctx

@[simp] private theorem requested_eq (cache : Requests p) (share) (q) (i) :
    requested (.indexed p) cache share q i = acceptsReadOnly p q i (.indexed p) := by
  simp only [requested,acceptsReadOnly,cache.property,deferredIndex,Thunk.get,Forwarded.preserves_eq,ite_self]

private def directWrites : Instr → Option (List Nat)
  | .step op .. => Range.writtenSlots true op
  | _ => some []

private theorem directWrites_eq (i : Nat) : (fun ins => (directWrites ins).any (!·.contains i)) = keeps i := by
  funext ins
  cases ins <;> rfl

/-- Share the ordinary preservation test across declared inputs. A known
    footprint covers both edges. Forwarded or possibly modified parameters
    still go through their original checks. -/
private def localWrites (ctx : Forwarding p) (q : CheckedProc) (size : Nat)
    (positions := readPositions q.decl) : Option (Std.HashSet Nat) :=
  if !positions.tail.isEmpty && q.decl.nativeLeaf.isNone && !q.decl.isMethod &&
      (ctx.specializations q.decl.name).isEmpty then
    q.code.foldlM (collectWrites size directWrites) {}
  else none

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
  apply or_iff_right_of_imp
  rintro ⟨kept,arg⟩
  unfold localWrites at kept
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
  rw [←Array.foldlM_toList,collectWrites_eq inside,directWrites_eq,Array.all_toList] at kept
  have all := (Bool.and_eq_true_iff.mp kept).2
  have yes : preserves p q i (.indexed p) := by simp [preserves,spec,readOnly,live,all]
  simp [Id.run,acceptsReadOnly,acceptsWith,Option.isNone_iff_eq_none.mp leaf,yes]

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
    let share := deferredIndex fun _ => sharedCalls q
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
  let owners := deferredIndex fun _ => StorageInputs.checked program arenas
  for proc in program.procs do
    let args := proc.decl.args.toArray
    let requests := readPositions proc.decl
    let inputs := requests.filter fun i => args[i]?.any (·.ty.isScalar)
    let writes := localWrites ctx proc args.size inputs
    let share := deferredIndex fun _ => sharedCalls proc fun name =>
      !inputs.tail.isEmpty || (ctx.find? name).any fun q =>
        let reads := readPositions q.decl
        !reads.isEmpty && (!reads.tail.isEmpty || sharedCalls q)
    let storage := StorageInputs.candidates ctx proc arenas
    for i in requests do
      let some input := args[i]? |
        throw s!"{proc.decl.location}: invalid readonly input position {i}"
      unless input.live do
        throw s!"{proc.decl.location}: readonly input '{input.name}' must be live"
      StorageInputs.checkBatch ctx cache.val owners proc input i storage
      if input.ty.isScalar && !requestedInput ctx cache proc args share writes i then
        throw s!"{input.location.getD proc.decl.location}: input '{input.name}' requires edit. {writeOrigin ctx proc i} Declare 'edit {input.name}' to update the caller's place or 'val {input.name}' to work on a copy."

def requireReadOnly {p : Checked} (ctx : Forwarding p) (cache : Requests p)
    (target : CheckedProc) (share : Bool) (position : Nat) (actual : String) : Result Unit :=
  if requested ctx cache share target position then .ok ()
  else .error s!"{actual} requires a verified read-only scalar parameter. '{target.decl.sourceName}.{target.decl.args[position]!.name}' may write back. {writeOrigin ctx target position} Supply a distinct writable place for this argument."

def candidateCalls (caller : CheckedProc) (slotCount firstLiteral : Nat) : List (Nat × ProcInstance × List Nat) :=
  Analysis.Indexed.filterMapArray caller.code fun pc ins =>
    match ins with
    | .step (.call name types args _) .. =>
      if allDistinct args && (slotCount == firstLiteral || args.all (· < firstLiteral)) then none
      else some (pc,⟨name,types⟩,args)
    | _ => none

def candidateArguments (slots : Array Slot) (firstLiteral : Nat) (args : List Nat) :=
  withRepeatedSlots 0 args fun repeated => Analysis.Indexed.filterMap args fun i slot =>
    let actual := slots[slot]!
    if (slot ≥ firstLiteral && FieldProjection.isActual actual.name && !actual.ty.isBorrowed) ||
      (actual.ty.isScalar && slot ≥ firstLiteral && isLiteralSlot actual.name) ||
      ((actual.ty.isScalar || actual.ty.isView) && repeated slot) then some (slot,i) else none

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
        (target,sharedCalls target)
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
          let (target,share) := scalar.get
          problemAt location (requireReadOnly ctx cache target share position what)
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
