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

/-- Scalar and fixed-array value bindings edit their private copies. Check the retained
    input with the same preservation rule as an ordinary read. -/
def readPositions (d : Proc) : List Nat :=
  if d.valueInputs.isEmpty then d.requiredReadOnly else
  Analysis.withMembers d.args.length d.valueInputs fun copied =>
    d.requiredReadOnly ++ Analysis.Indexed.filterMap d.args fun i s =>
      if (s.ty.isScalar || (s.ty matches .array ..)) && copied s.name then some i else none

/-- A lent scalar or fixed array needs a retained input with a checked read role. -/
def readsLent (caller d : Proc) (ty : Ty) (s : Slot) : Bool :=
  (scalarType caller ty || (s.ty matches .array ..)) &&
    s.live && d.liveOnExit true s && d.liveOnExit false s &&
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

/-- A linked worker supplies its own scalar read grants. Other workers
    use the supplied body check. -/
abbrev withGrants (q : CheckedProc) (width : Nat)
    (granted : (Nat → Bool) → α) (inspect : Unit → α) :=
  match q.decl.nativeLeaf with
  | some (.linked w) => Analysis.withMembers width w.readOnly granted
  | _ => inspect ()

abbrev withGrant (q : CheckedProc) (i : Nat) (inspect : Unit → Bool) :=
  withGrants q 1 (· i) inspect

def eligible (callee : CheckedProc) (i : Nat) : Bool :=
  if callee.decl.nativeLeaf.isSome then Foreign.retainedInput callee.decl i
  else callee.decl.args[i]?.any (scalarCandidate callee.decl i)

/-- Prepare the eligibility tests once for the selected worker's entire walk. -/
@[inline] def withAllowedSlots (slots : Array Slot) (q : CheckedProc) (read : (Nat → Bool) → α) : α :=
  if q.decl.nativeLeaf.isSome then Foreign.withRetainedInputs q.decl slots read
  else read fun i => slots[i]?.any (scalarCandidate q.decl i)

theorem withAllowedSlots_eq (q : CheckedProc) (read : (Nat → Bool) → α) :
    withAllowedSlots q.decl.args.toArray q read = read (eligible q) := by
  simp only [withAllowedSlots,Foreign.withRetainedInputs_eq]
  split <;> rename_i native <;> apply congrArg read <;> funext i <;> simp [eligible,native]

def readOnly (callee : CheckedProc) (i : Nat) : Bool :=
  eligible callee i && callee.code.all (keeps i)

abbrev Formal := CallFrame.Formal

def primitiveKeeps (i : Nat) (op : Op) (ok := true) : Bool :=
  match written ok op with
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

/-- A caller keeps its slot if every matching formal retains it and
    receives the whole argument. -/
abbrev keepsActual (args : List Nat) (ws : List CallWindow) (i : Nat) (held : Nat → Bool) :=
  Analysis.Indexed.all args fun j a => a != i || (held j && !ws.any (·.position == j))

theorem keepsActual_iff :
    keepsActual args ws i held ↔ ∀ j, (i,j) ∈ args.zipIdx → held j ∧ ws.any (·.position == j) = false := by
  simp [keepsActual,Analysis.Indexed.all,List.all_eq_true,Prod.forall,Decidable.or_iff_not_imp_left]
  exact ⟨fun h j m => h i j m rfl,fun h _ j m eq => h j (eq ▸ m)⟩

theorem keepsActual_congr {args : List Nat} {left right : Nat → Bool}
    (eq : ∀ j, (i,j) ∈ args.zipIdx → left j = right j) :
    keepsActual args ws i left = keepsActual args ws i right := by
  rw [Bool.eq_iff_iff,keepsActual_iff,keepsActual_iff]
  constructor <;> intro h j m <;> simpa only [eq j m] using h j m

@[simp] theorem keepsActual_map {edit : CallWindow → CallWindow} (same : ∀ w, (edit w).position = w.position) :
    keepsActual args (ws.map edit) i held = keepsActual args ws i held := by
  simp [keepsActual,Function.comp_def,same]

@[inline] def permitsWith (kept : Nat → Op → Bool) (has : Formal → Bool) (i : Nat) : Instr → Bool
  | .step (.call name _ args windows) .. => keepsActual args windows i fun j => has (name,j)
  | .step op .. => kept i op
  | _ => true

abbrev permits (d : Proc) (formals : List Formal) := permitsWith (formalKeeps d) formals.contains

/-- The package can reuse native retention to publish language reads
    only when each linked scalar kept by value also has a read grant. -/
def grantsRetained (p : Checked) :=
  p.procs.all fun q => match q.decl.nativeLeaf with
    | some (.linked w) =>
      let args := q.decl.args.toArray
      Analysis.withMembers w.retained.length w.readOnly fun has =>
        w.retained.all fun i => has i || !(args[i]?).any (·.ty.isScalar)
    | _ => true

/-- Build graph-wide facts at most once, and only if forwarding needs them. -/
structure Forwarding (p : Checked) where
  find? : String → Option CheckedProc
  bound : Thunk Nat := Thunk.mk fun _ => p.procs.foldl (fun n proc => n + proc.decl.args.length) 0
  grants : Thunk Bool := deferredIndex fun _ => grantsRetained p
  methods : Thunk (MethodIndex p.methods) := Thunk.pure ⟨_,rfl⟩

abbrev Forwarding.direct (p : Checked) : Forwarding p := { find? := p.findProc? }

def Forwarding.indexed (p : Checked)
    (procs := Thunk.mk fun _ => p.proceduresByName) : Forwarding p :=
  { find? := fun n => procs.get[n]?
    methods := deferredIndex fun _ =>
      p.methods.index (min p.methods.length (p.procs.countP (!·.decl.isMethod))) }

abbrev validatesWith (ctx : Forwarding p) (check : CheckedProc → Nat → (Unit → Bool) → Bool)
    (has : Formal → Bool) (key : Formal) :=
  (ctx.find? key.1).any fun q => check q key.2 fun _ =>
    eligible q key.2 && q.code.all (permitsWith (formalKeeps q.decl) has key.2)

def validates (p : Checked) (formals : List Formal) (key : Formal)
    (ctx := Forwarding.direct p) : Bool :=
  validatesWith ctx (fun _ _ body => body ()) formals.contains key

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

abbrev through (ctx : Forwarding p) (q : CheckedProc) (i : Nat)
    (check : (Formal → Bool) → Formal → Bool) (direct := readOnly) :=
  ((ctx.specializations q.decl.name).isEmpty && direct q i) ||
    let key := (q.decl.name,i)
    Frontier.withPlan ctx (visit ctx) key fun xs has => has key && xs.all (check has)

def preserves (p : Checked) (callee : CheckedProc) (i : Nat)
    (ctx := Forwarding.direct p) : Bool :=
  through ctx callee i (validatesWith ctx (fun _ _ body => body ()))

/-- A numeric template can bypass concrete instance checking only when
    its inputs have both physical preservation and the language grant. -/
def templateRead (p : Checked) (q : CheckedProc) (i : Nat) (ctx := Forwarding.direct p) :=
  let both := fun q i (kept : Unit → Bool) => withGrant q i (fun _ => true) && kept ()
  through ctx q i (validatesWith ctx both) fun q i => both q i fun _ => readOnly q i

theorem template_preserves (ok : templateRead p q i ctx) : preserves p q i ctx := by
  simp only [templateRead,preserves,through,Frontier.withPlan,Bool.or_eq_true,Bool.and_eq_true,List.all_eq_true] at ok ⊢
  rcases ok with direct | ⟨root,all⟩
  · exact .inl ⟨direct.1,direct.2.2⟩
  refine .inr ⟨root,fun j m => ?_⟩
  have held := all j m
  unfold validatesWith at held ⊢
  cases h : ctx.find? j.1 <;> simp only [h,Option.any] at held ⊢ <;> try contradiction
  exact (Bool.and_eq_true_iff.mp held).2

end Vive.Core.ScalarInputs
