import Vive.Core.WrittenSlots
import Vive.Core.CallFrame.Queue
import Vive.Core.CallFrame.Edges
import Vive.Core.ValueInputs.Cleanup
import Vive.Core.Foreign.SlotEffects
import Vive.Core.SlotUse
import Vive.Core.Instantiation.MethodIndex

namespace Vive.Core.ScalarInputs

/-- Storage constructors and shared reads write only their destination.
    A derived comparator receives both references and its result. -/
def written (ok : Bool) : Op → Option (List Nat)
  -- Dispatch chooses an edge. The worker calls account for their own writes.
  | .joinStart => some []
  | .protocol op => some (match op with | .recvWord _ dst => [dst] | _ => [])
  | .init dst _ | .sinit dst _ | .borrow dst .. | .openSlice dst .. => some [dst]
  | .equal .. => some []
  | .compareKeys dst .. | .hash dst .. => some [dst]
  | .relateRefs _ dst a b => some [a,b,dst]
  | op => Range.writtenSlots ok op

/-- The success footprint covers writes on either return edge. Unknown writes
    or passing the slot to another call prevent this certificate. -/
def untouched (i : Nat) (op : Op) := Range.preservesSlot i op

def keeps (i : Nat) : Instr → Bool
  | .step op .. => untouched i op
  | _ => true

/-- A numeric parameter has scalar storage at every admitted type. -/
def scalarType (d : Proc) : Ty → Bool
  | .var n => (d.bounds.any fun (k,x) => (k matches .integer | .floating) && x == n) && d.params.contains n
  | ty => ty.isScalar

/-- A scalar value binding edits its private copy. Check the retained
    input with the same preservation rule as an ordinary read. -/
def readPositions (d : Proc) : List Nat :=
  if d.valueInputs.isEmpty then d.requiredReadOnly else
  Analysis.withMembers d.args.length d.valueInputs fun copied =>
    d.requiredReadOnly ++ Analysis.Indexed.filterMap d.args fun i s =>
      if s.ty.isScalar && copied s.name then some i else none

/-- A loan permits a declared read or a private copy of scalar storage. -/
def readsLent (caller d : Proc) (ty : Ty) (s : Slot) : Bool :=
  scalarType caller ty && s.live && d.liveOnExit true s && d.liveOnExit false s &&
    (d.valueInputs.contains s.name || d.requiredReadOnly.contains (d.args.findIdx (·.name == s.name)))

/-- A bare type parameter can accept a scalar under a read promise.
    The forwarding walk checks available bodies. Linking checks each
    method implementation after substitution. -/
@[inline] def scalarCandidate (d : Proc) (i : Nat) (s : Slot) : Bool :=
  if d.isMethod then d.valueInputs.contains s.name ||
    ((s.ty.isScalar || s.ty matches .var _) && d.requiredReadOnly.contains i)
  else s.live && (scalarType d s.ty || match s.ty with
    | .var n => d.requiredReadOnly.contains i && d.params.contains n
    | _ => false)

/-- A retained word can cross the native boundary by value without a
    language-level grant to supply a read-only actual. -/
def linkedReads? (d : Proc) : Option (List Nat) :=
  match d.nativeLeaf with
  | some (.linked w) => some w.readOnly
  | _ => none

def eligible (callee : CheckedProc) (i : Nat) : Bool :=
  if callee.decl.nativeLeaf.isSome then
    Foreign.retainedInput callee.decl i && (linkedReads? callee.decl).all (·.contains i)
  else callee.decl.args[i]?.any (scalarCandidate callee.decl i)

/-- Prepare the eligibility tests once for the selected worker's entire walk. -/
@[inline] def withAllowedSlots (slots : Array Slot) (q : CheckedProc) (read : (Nat → Bool) → α) : α :=
  if q.decl.nativeLeaf.isSome then
    Foreign.withRetainedInputs q.decl slots fun kept =>
      match linkedReads? q.decl with
      | some ids => Analysis.withMembers slots.size ids fun allowed => read fun i => kept i && allowed i
      | none => read kept
  else read fun i => slots[i]?.any (scalarCandidate q.decl i)

theorem withAllowedSlots_eq (q : CheckedProc) (read : (Nat → Bool) → α) :
    withAllowedSlots q.decl.args.toArray q read = read (eligible q) := by
  unfold withAllowedSlots
  split
  · rename_i native
    rw [Foreign.withRetainedInputs_eq]
    cases e : linkedReads? q.decl <;>
      simp only [Analysis.withMembers] <;> apply congrArg read <;>
      funext i <;> simp [eligible,native,e]
  · rename_i native
    apply congrArg read
    funext i
    simp [eligible,native]

def readOnly (callee : CheckedProc) (i : Nat) : Bool :=
  eligible callee i && callee.code.all (keeps i)

abbrev Formal := CallFrame.Formal

def primitiveKeeps (i : Nat) (op : Op) : Bool :=
  match written true op with
  | some changed => !changed.contains i
  | none => SlotUse.disjoint i op

/-- Batch the per-slot rule. Without a write summary, discard every
    explicit operand, or the whole frame if its effects are implicit. -/
@[inline] def clobbers (ok : Bool) (op : Op) : Option (List Nat) :=
  match written ok op with
  | some changed => some changed
  | none => if op.implicitFrame then none else some (SlotUse.fold op [] fun xs _ i => i :: xs)

/-- Saving or popping a word changes the named bank. Cleanup skips
    the physical slot and bank backing a value input. -/
def bankKeeps (d : Proc) (cmd : IR.Bank) (i : Nat) : Bool :=
  match cmd with
  | .save bank _ => i != bank
  | .restore dst bank => i != dst && i != bank
  | .copy dst .. | .views dst _ => i != dst
  | .cleanup => ValueInputs.retained d i

@[inline] def formalKeeps (d : Proc) (i : Nat) : Op → Bool
  | .bank cmd => bankKeeps d cmd i
  | op => primitiveKeeps i op

@[inline] def permitsWith (kept : Nat → Op → Bool) (has : Formal → Bool) (i : Nat) : Instr → Bool
  | .step (.call name _ args windows) .. => Analysis.Indexed.all args fun j a =>
      a != i || (has (name,j) && !windows.any (·.position == j))
  | .step op .. => kept i op
  | _ => true

abbrev permits (d : Proc) (formals : List Formal) := permitsWith (formalKeeps d) formals.contains

/-- Build graph-wide facts at most once, and only if forwarding needs them. -/
structure Forwarding (p : Checked) where
  find? : String → Option CheckedProc
  bound : Thunk Nat := Thunk.mk fun _ => p.procs.foldl (fun n proc => n + proc.decl.args.length) 0
  linked : Thunk Bool := Thunk.mk fun _ => p.procs.any (fun q => q.decl.nativeLeaf matches some (.linked _))
  methods : Thunk (MethodIndex p.methods) := Thunk.pure ⟨_,rfl⟩

abbrev Forwarding.direct (p : Checked) : Forwarding p := { find? := p.findProc? }

def Forwarding.indexed (p : Checked)
    (procs := Thunk.mk fun _ => p.proceduresByName) : Forwarding p :=
  { find? := fun n => procs.get[n]?
    methods := deferredIndex fun _ =>
      p.methods.index (min p.methods.length (p.procs.countP (!·.decl.isMethod))) }

abbrev validatesWith (ctx : Forwarding p) (has : Formal → Bool) (key : Formal) : Bool :=
  (ctx.find? key.1).any fun proc =>
    eligible proc key.2 && proc.code.all (permitsWith (formalKeeps proc.decl) has key.2)

def validates (p : Checked) (formals : List Formal) (key : Formal)
    (ctx := Forwarding.direct p) : Bool := validatesWith ctx formals.contains key

/-- Explicit targets of a generic procedure that also has a default body. -/
def specializations (p : Checked) (name : String) (lookup := fun n => p.methods.lookup n) : List (List Ty × String) :=
  match lookup name with
  | some b => if b.hasDefault then b.targets else []
  | none => []

abbrev Forwarding.specializations (ctx : Forwarding p) (name : String) :=
  ScalarInputs.specializations p name ctx.methods.get.read.lookup

def visit (ctx : Forwarding p) (key : Formal) :=
  (ctx.find? key.1).elim [] fun q => CallFrame.forwards q.code (· == key.2)

def children (ctx : Forwarding p) (follow : Formal → List Formal) (key : Formal) :=
  (ctx.specializations key.1).map (fun row => (row.2,key.2)) ++ follow key

/-- Mark a formal as soon as it is queued. Moving it to the result
    preserves membership, even for recursive calls. -/
abbrev Frontier := CallFrame.Scheduling.Agenda Formal

namespace Frontier

open CallFrame.Scheduling (send Synced)

def walk (next : Formal → List Formal) : Nat → Frontier → List Formal → Frontier
  | 0, q, seen => (seen,if q.1.isEmpty then q.2 else .ofList seen)
  | _ + 1, ([],known), seen => (seen,known)
  | n + 1, (k :: todo,known), seen =>
    walk next n ((next k).foldl send (todo,known)) (k :: seen)

/-- Queue each method alternative and forwarded argument. The total
    number of formal positions bounds the search. -/
def closure (ctx : Forwarding p) (follow : Formal → List Formal) (key : Formal) :=
  walk (children ctx follow) ctx.bound.get ([key],.ofList [key]) []

/-- If the budget expires, exclude any still pending positions. -/
theorem contains_eq (ctx : Forwarding p) (follow) (key) :
    (closure ctx follow key).2.contains = (closure ctx follow key).1.contains := by
  let next := children ctx follow
  have covered (n q s) (h : Synced q s) :
      (walk next n q s).2.contains = (walk next n q s).1.contains := by
    induction n generalizing q s with
    | zero =>
      funext x
      by_cases done : q.1 = []
      · apply Bool.eq_iff_iff.mpr
        simpa [walk,done,Std.HashSet.mem_iff_contains] using h.queued x
      · simp [walk,List.isEmpty_eq_false_iff.mpr done]
    | succ n ih =>
      obtain ⟨todo,known⟩ := q
      cases todo with
      | nil => funext x; apply Bool.eq_iff_iff.mpr; simpa [walk,Std.HashSet.mem_iff_contains] using h.queued x
      | cons k todo => exact ih _ _ (h.visit.batch (next k)).1
  exact covered _ _ _ (Synced.initial (by simp))

/-- Inspect the ordered formals using the membership index from the walk. -/
abbrev withPlan (ctx : Forwarding p) (follow : Formal → List Formal) (key : Formal)
    (read : List Formal → (Formal → Bool) → α) :=
  let xs := (closure ctx follow key).1
  read xs xs.contains

@[inline] private def indexed (ctx : Forwarding p) (follow : Formal → List Formal) (key : Formal)
    (read : List Formal → (Formal → Bool) → α) :=
  let found := closure ctx follow key
  read found.1 found.2.contains

@[csimp] private theorem indexed_eq : @withPlan = @indexed := by
  funext p α ctx follow key read
  simp only [withPlan,indexed,contains_eq]

end Frontier

def forwardingPlan (p : Checked) (key : Formal) (ctx := Forwarding.direct p) :=
  (Frontier.closure ctx (visit ctx) key).1

def preserves (p : Checked) (callee : CheckedProc) (i : Nat)
    (ctx := Forwarding.direct p) : Bool :=
  ((ctx.specializations callee.decl.name).isEmpty && readOnly callee i) || Id.run do
    let key := (callee.decl.name,i)
    return Frontier.withPlan ctx (visit ctx) key fun xs has =>
      has key && xs.all (validatesWith ctx has)

end Vive.Core.ScalarInputs
