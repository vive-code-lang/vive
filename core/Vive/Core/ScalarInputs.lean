import Vive.Core.FieldProjection
import Vive.Core.Check.BankEffects
import Vive.Core.IR.SlotCounts
import Vive.Analysis.Indexed.Array
import Vive.Analysis.Indexed.Monadic
import Vive.Core.SourceScope
import Vive.Core.ScalarInputs.Uses
import Vive.Core.ScalarInputs.WordActual
import Vive.Core.StorageInputs
import Vive.Core.ValueInputs

namespace Vive.Core.ScalarInputs

/-- The linked grant can cover an input carried by address. Other
    foreign entries rely on their retained inputs. -/
abbrev acceptsWith (target : CheckedProc) (i : Nat) (localRead : Unit → Bool) : Bool :=
  withGrant target i fun _ =>
    if target.decl.nativeLeaf.isSome then Foreign.retainedInput target.decl i else localRead ()

/-- Inspect the reachable bodies and linked grants together. -/
def acceptsReadOnly (p : Checked) (target : CheckedProc) (i : Nat)
    (ctx := Forwarding.direct p) : Bool :=
  acceptsWith target i fun _ => through ctx target i (validatesWith ctx withGrant)

/-- On refusal, find the operation that failed the same preservation test in
    the forwarding graph. Report its location even if the write is in a helper. -/
private def writeOrigin {p : Checked} (ctx : Forwarding p) (proc : CheckedProc) (i : Nat) : String :=
  Frontier.withPlan ctx (visit ctx) (proc.decl.name,i) fun formals has => Id.run do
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

/-- A batch of inspections shares procedure lookup and forwarding evidence. -/
structure Reader (p : Checked) where
  context : { ctx : Forwarding p // ctx = .indexed p } := ⟨_,rfl⟩
  cache : Requests p := ⟨_,rfl⟩

/-- The shared reader computes exactly the ordinary scalar permissions. -/
abbrev Reader.withInputs {p : Checked} (_reader : Reader p) (q : CheckedProc) (use : (Nat → Bool) → α) : α :=
  use (fun i => acceptsReadOnly p q i (.indexed p))

/-- Resolve a linked grant or a foreign exit mask once. For an ordinary
    worker, build its direct and forwarding evidence only on demand. -/
private def preparedInputs {p : Checked} (reader : Reader p) (q : CheckedProc) (use : (Nat → Bool) → α) : α :=
  withGrants q q.decl.args.length use fun _ =>
  if q.decl.nativeLeaf.isSome then Foreign.withRetainedInputs q.decl q.decl.args.toArray use else
  let ctx := reader.context.val
  let batch := deferredIndex fun _ =>
    let args := q.decl.args.toArray
    let inputs := (readPositions q.decl).filter fun i => args[i]?.any (·.ty.isScalar)
    !inputs.tail.isEmpty
  let direct := deferredIndex fun _ =>
    if batch.get && !q.decl.isMethod && (ctx.specializations q.decl.name).isEmpty then
      Forwarded.directInputs q else #[]
  let share := deferredIndex fun _ => batch.get || sharedCalls q fun name =>
    (ctx.find? name).any fun target =>
      let reads := readPositions target.decl
      !reads.isEmpty && (!reads.tail.isEmpty || sharedCalls target)
  use fun i => direct.get[i]?.join.isSome ||
    if share.get then reader.cache.val.get.authorizes p ctx q i
    else through ctx q i (validatesWith ctx withGrant)

@[csimp] private theorem withInputs_eq : @Reader.withInputs = @preparedInputs := by
  funext α p reader q use
  unfold Reader.withInputs preparedInputs withGrants
  split
  · rename_i w linked
    simp only [acceptsReadOnly,acceptsWith,withGrant,withGrants,linked,Analysis.withMembers]
  split
  · rw [Foreign.withRetainedInputs_eq]
    congr 1
    funext i
    simp_all [acceptsReadOnly,acceptsWith,withGrant,withGrants]
  rename_i ordinary
  have leaf : q.decl.nativeLeaf = none := by simpa using ordinary
  simp only [reader.context.property,reader.cache.property,deferredIndex,Thunk.get,Forwarded.authorizes_eq,ite_self]
  congr 1
  funext i
  simp only [acceptsReadOnly,acceptsWith,withGrant,withGrants,leaf,Option.isSome_none,Bool.false_eq_true,if_false]
  split
  case isFalse => simp
  rename_i batch
  have local_ := (Bool.and_eq_true_iff.mp batch).2
  symm
  apply Bool.eq_iff_iff.mpr
  rw [Bool.or_eq_true,or_iff_right_iff_imp,Forwarded.directInputs_eq]
  intro kept
  simp [through,local_,kept]

/-- Ordinary logical inputs and explicit physical reads preserve scalar
    values and owned storage. A borrowed input has its own loan permissions. -/
def checkRequiredReadOnly (program : Checked) (cache : Requests program := ⟨_,rfl⟩) : Result Unit := do
  let ctx := Forwarding.indexed program
  let arenas := StorageInputs.Arenas.forLoans program
  let owners := deferredIndex fun _ => StorageInputs.checked program arenas
  let reader : Reader program := ⟨⟨ctx,rfl⟩,cache⟩
  for proc in program.procs do
    let args := proc.decl.args.toArray
    let requests := readPositions proc.decl
    let storage := StorageInputs.candidates ctx proc arenas
    reader.withInputs proc fun read => do
      for i in requests do
        let some input := args[i]? |
          throw s!"{proc.decl.location}: invalid readonly input position {i}"
        unless input.live do
          throw s!"{proc.decl.location}: readonly input '{input.name}' must be live"
        StorageInputs.checkBatch ctx cache.val owners proc input i storage
        if input.ty.isScalar && !read i then
          throw s!"{input.location.getD proc.decl.location}: input '{input.name}' requires edit. {writeOrigin ctx proc i} Declare 'edit {input.name}' to update the caller's place or 'val {input.name}' to work on a copy."

structure CandidateCall where
  pc : Nat
  target : ProcInstance
  args : List Nat
  distinct : Decidable args.Nodup := decideDistinct args

def candidateCalls (caller : CheckedProc) (firstLiteral : Nat) : List CandidateCall :=
  let allOriginal := caller.decl.slotCount == firstLiteral
  Analysis.Indexed.filterMapArray caller.code fun pc ins =>
    match ins with
    | .step (.call name types args _) .. =>
      let distinct := decideDistinct args
      if @decide _ distinct && (allOriginal || args.all (· < firstLiteral)) then none
      else some ⟨pc,⟨name,types⟩,args,distinct⟩
    | _ => none

/-- Each selected position needs one check against the linked worker. -/
inductive InputUse where
  | shareBank | copyField | readValue

structure ActualCheck where
  slot : Nat
  position : Nat
  use : InputUse

def candidateArguments (slots : Array Slot) (firstLiteral : Nat) (args : List Nat)
    (distinct : Decidable args.Nodup := decideDistinct args) : List ActualCheck :=
  let choose (repeated : Nat → Bool) : List ActualCheck := Analysis.Indexed.filterMap args fun i slot =>
    let actual := slots[slot]!
    if repeated slot then some ⟨slot,i,if actual.ty.isView then .shareBank else .readValue⟩
    else if slot < firstLiteral then none
    else if FieldProjection.isActual actual.name && !actual.ty.isBorrowed then
      some ⟨slot,i,if actual.ty.owns then .copyField else .readValue⟩
    else if actual.ty.isScalar && isLiteralSlot actual.name then some ⟨slot,i,.readValue⟩ else none
  if @decide _ distinct then choose (fun _ => false) else withRepeatedSlots 0 args choose

private def copyFailure (caller : CheckedProc) (slots : Array Slot) (slot : Nat) (target : Proc) (pos : Nat) : String := Id.run do
  let src? := caller.code.findSome? fun
    | .step (.scalar dst (.project src _)) .. => if dst == slot then some src else none
    | _ => none
  if let some src := src? then
    let root := (Slot.addresses slots)[src]!.1
    if caller.decl.requiredReadOnly.contains root && slots[root]!.ty.owns then
      let name := (caller.decl.sourceSlots.lookup slots[root]!.name).getD slots[root]!.name
      return s!"input '{name}' requires edit. '{target.sourceName}' may write its field. Declare 'edit {name}' to update the caller's place. If the type permits copying, use 'val {name}' to work on a copy."
  return s!"{slots[slot]!.name} requires a read-only or value parameter. Supply a writable place for '{target.sourceName}.{target.args[pos]!.name}'."

/-- Successful checks carry their evidence across call sites. -/
structure Inspected (p : Checked) where
  banks : {seen // BankEffects.Inspected p seen} := ⟨{},.empty⟩
  scalars : Std.DHashMap Formal (fun k => PLift (acceptsReadOnly p p.proceduresByName[k.1]! k.2 (.indexed p))) := {}

/-- Repeated positions and literals have no separate caller places available
    for writeback. Once a resolved parameter is verified, every call in this
    checked program can use that result. -/
def checkCalls (program : Checked) (sources : List Proc) (cache : Requests program := ⟨_,rfl⟩) : Result Unit := do
  let byName := deferredIndex fun _ => program.proceduresByName
  let ctx := Forwarding.indexed program byName
  let tables := deferredIndex fun _ => BankEffects.index byName.get
  let bank := fun k => BankEffects.forwarding program.methods tables.get k
  let reader : Reader program := ⟨⟨ctx,rfl⟩,cache⟩
  discard <| Analysis.Indexed.foldPairsM program.procs sources ({} : Inspected program) fun seen _ caller source => do
    let firstLiteral := source.slotCount
    let calls := candidateCalls caller firstLiteral
    if calls.isEmpty then return seen
    let slots := (ValueInputs.bodyScope caller.decl).slots.toArray
    calls.foldlM (init := seen) fun seen ⟨pc,inst,args,distinct⟩ => do
      let selected := candidateArguments slots firstLiteral args distinct
      if selected.isEmpty then return seen
      let location := fun _ : Unit => caller.decl.body[pc]!.location
      let scalar := deferredIndex fun _ =>
        let target := byName.get[inst.name]!
        reader.withInputs target (target,·)
      selected.foldlM (init := seen) fun seen ⟨slot,position,use⟩ => do
        match use with
        | .shareBank =>
          if BankEffects.needsSelection program caller.decl inst.types then return seen
          let key := (inst,position)
          if seen.banks.val.contains key then return seen
          match run : Analysis.Reachable.extendFromRoots [key] bank seen.banks.val with
          | .ok more => return {seen with banks := ⟨more,.extend seen.banks.property run⟩}
          | .error why => problemAt (location ()) (.error s!"repeated view slot '{slots[slot]!.name}' shares its auxiliary bank with {why}")
        | .copyField =>
          let target := byName.get[inst.name]!
          unless StorageInputs.acceptsCopy ctx target position do
            throw s!"{location ()}: {copyFailure caller slots slot target.decl position}"
          return seen
        | .readValue =>
          let key := (inst.name,position)
          if seen.scalars.contains key then return seen
          if ok : scalar.get.2 position then return {seen with scalars := seen.scalars.insert key ⟨ok⟩}
          let target := scalar.get.1
          let actual := slots[slot]!
          let what := if FieldProjection.isActual actual.name then actual.name
            else if isLiteralSlot actual.name then "a word literal" else s!"repeated '{actual.name}'"
          problemAt (location ()) (.error s!"{what} requires a verified read-only scalar parameter. '{target.decl.sourceName}.{target.decl.args[position]!.name}' may write back. {writeOrigin ctx target position} Supply a distinct writable place for this argument.")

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
