-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Loans.Projection
import Vive.Core.Loans.Rebase
import Vive.Core.Loans.Homes
import Vive.Analysis.Membership.Decide
import Vive.Core.Typing.Indexed
import Vive.Core.Typing.Origins
import Vive.Core.Typing.Records
import Vive.Core.Check.ChildLoans
import Vive.Core.Check.PlaceLoans.Paths
import Vive.Core.ValueInputs
import Vive.Core.ScalarInputs.Forwarding

/-! A context is an exact frame. Joins may weaken a forgettable value or
    retain more possible parents of a read. Other owners agree exactly. -/
namespace Vive.Core.Typing
open Analysis (indexedMembers)

abbrev Frame := Array SlotState

-- Inline implication to avoid a closure for each formal and borrowed slot.
@[inline] local instance decideImplication {p} (P : p → Prop) [Decidable p] [∀ h, Decidable (P h)] :
    Decidable (∀ h, P h) := inline (forall_prop_decidable P)

def Env.windowHomes (g : Env) := WindowHomes.ofSlots g.slot g.records

def entry (g : Env) : Frame :=
  let names := g.rootReader
  g.slots.mapIdx fun i slot => if slot.live then (names.val i).elim .live .loan else .vacant

def occupied : SlotState → Bool
  | .live | .child .. | .loan _ | .unresolved => true
  | _ => false

def forgettable (s : Slot) := s.derivedForget.isSome || s.ty.isScalar || (s.ty matches .var _ | .host _)

abbrev reader := SlotState.isRead

theorem reader_occupied (h : reader s) : occupied s := by
  cases s <;> first | rfl | contradiction

def returnedWindows (g : Env) :=
  (List.range g.slots.size).filter fun i => Check.Flow.rebases (g.slot i)

private def windowSlots (g : Env) := g.windows.get.val.rows

@[csimp] private theorem returnedWindows_eq : returnedWindows = windowSlots := by
  funext g
  rw [returnedWindows,windowSlots,g.windows.get.property,WindowIndex.ofSlots,Check.Flow.namedWindows_eq]
  congr 1
  funext i
  cases h : g.slots[i]? <;> simp [Env.ty,Env.slot,getElem!_def,h]

def promote (f : Frame) (ending : List Nat) (i : Nat) : SlotState :=
  (WindowOrigins.update f ending i).getD (f[i]?.getD .vacant)

/-- For a group of ending loans, derive every changed descriptor from
    the same input frame. Slots with no retiring parent are untouched. -/
@[inline] def writeWindow (f : Frame) (ending : List Nat) (out : Frame) (i : Nat) :=
  match inline (WindowOrigins.update f ending i) with
  | some state => out.setIfInBounds i state
  | none => out

def retire (g : Env) (f : Frame) (op : Op) : Frame :=
  let ending := endingSlots op
  if ending.isEmpty then f else (returnedWindows g).foldl (writeWindow f ending) f

/-- A surviving loan keeps any named lenders. Every path from a
    shared reference through retiring descriptors must reach a surviving parent. -/
def Retirable (g : Env) (f : Frame) (op : Op) : Prop :=
  (endingSlots op).isEmpty ∨
    (WindowOrigins.Relocatable g.slots (scheduled op) f (endingSlots op) (returnedWindows g) ∧
     WindowOrigins.retained? (fun i => (ValueInputs.workingNames g.caller)[i]!)
       (fun i => (g.slot i).origins) (retire g f op) (endingSlots op) (returnedWindows g) = none)

instance : Decidable (Retirable g f op) := by
  let w := g.windows.get.val
  have names : (fun i : Nat => (ValueInputs.workingNames g.caller)[i]!) = (fun i => w.names.get[i]!) := by
    unfold w
    rw [g.windows.get.property]
    funext i
    simp [WindowIndex.ofSlots,Thunk.get,getElem!_def]
  have known : WindowOrigins.lenders (fun i => (g.slot i).origins) (returnedWindows g) = w.known := by
    rw [returnedWindows_eq]
    unfold windowSlots w
    rw [g.windows.get.property]
    rfl
  unfold Retirable
  rw [names,known]
  infer_instance

def unprojected (s : SlotState) := s matches .borrowed _ none | .alternatives .. | .unresolved

/-- The explicit and principal rules can require different representations of a widened reader. -/
def Widening (target : SlotState → Prop) (slot : Slot) (a b : SlotState) : Prop :=
  a = b ∨ (forgettable slot ∧ b = .maybeScalar ∧ a.parents = []) ∨
    (reader a ∧ slot.ty.isLoan ∧ target b ∧ a.parents ⊆ b.parents)

/-- A join can discard an exact projection or add parents. It cannot grant
    a new field projection, revive an owner or erase an affine obligation. -/
abbrev Weakens := Widening (fun s => unprojected s)

instance : Decidable (Weakens slot a b) := by unfold Weakens Widening; infer_instance

def Fits (g : Env) (a b : Frame) : Prop :=
  a.size = g.slots.size ∧ b.size = g.slots.size ∧ ∀ i ∈ List.range g.slots.size,
    Weakens (g.slot i) (a[i]?.getD .vacant) (b[i]?.getD .vacant)

/-- Compare shared frames and their loan origins without rebuilding either. -/
def equalFrame : DecidableEq Frame := fun a b =>
  withPtrEqDecEq a b fun _ => decidable_of_iff (a == b) beq_iff_eq

instance : Decidable (Fits g a b) := by
  unfold Fits
  refine @instDecidableAnd _ _ inferInstance (@instDecidableAnd _ _ inferInstance ?_)
  match equalFrame a b with
  | isTrue same => exact isTrue (by subst b; exact fun _ _ => .inl rfl)
  | isFalse _ => exact decideRange _ _

def Holds (f : Frame) (i : Nat) (live : Bool) : Prop :=
  if live then Found f[i]? fun s => occupied s else f[i]? = some .vacant

instance : Decidable (Holds f i live) := by unfold Holds; split <;> infer_instance

def Available (f : Frame) (i : Nat) (window : Option (List Nat) := none) : Prop :=
  ∀ s ∈ f.toList, i ∈ s.parents → Found window fun w =>
    ∃ first ∈ (match s with | .child _ k => [k] | _ => []), first ∉ w

/-- An ordinary access only needs the direct loan test used at admission.
    A scoped window can also coexist with disjoint child intervals. -/
@[inline] private def decideAvailable (f : Frame) (roots : LoanRoots) (exact_ : roots.contains = SlotState.hasLoan f)
    (i : Nat) (w : Option (List Nat)) : Decidable (Available f i w) := by
  cases w
  · exact decidable_of_iff (roots.contains i = false) (by
      simp [Available,Found,exact_,SlotState.hasLoan,← Array.any_toList,SlotState.mem_parents])
  · unfold Available; infer_instance

instance : Decidable (Available f i w) := decideAvailable f ⟨SlotState.hasLoan f⟩ rfl i w

/-- Unlike a union of possible read roots, a scoped position carries a
    specific view or an ordered pair of views. -/
def From (g : Env) (f : Frame) (dst : Nat) (src : Roots) : Prop :=
  ∀ expected ∈ (g.roots dst).toList, ∀ parent ∈ src.roots,
    g.windowHomes.Covers (g.ty dst).isWindow f expected.roots parent

instance : Decidable (From g f dst src) := by unfold From; infer_instance

def issued (g : Env) (dst : Nat) (src : Roots) : SlotState :=
  if (g.ty dst).isWindow then .loan src else .loan ((g.roots dst).getD src)

def capture (g : Env) (q : Proc) (args : List Nat) (i : Nat) (s : Slot) (ok : Bool) : Option SlotState :=
  if !q.liveOnExit ok s then some .vacant
  else match formalRoots q args s with
    | some src => some (issued g i src)
    | none => if s.ty.isBorrowed then none else some .live

def callWrites (g : Env) (d : Proc) (args : List Nat) (ok : Bool) :=
  (args.zip d.args).filterMap fun (i,s) => (capture g d args i s ok).map (i,·)

/-- Share the exit mask and both frames' lender lookups across captures. -/
private def preparedWrites (g : Env) (d : Proc) (args : List Nat) (ok : Bool) :
    {xs // xs = callWrites g d args ok} := by
  let mask := indexedMembers args.length (if ok then d.yes else d.no)
  let names := g.rootReader
  let actual := formalReader d args
  unfold callWrites capture issued Proc.liveOnExit
  rw [← mask.property, ← names.property, ← actual.property]
  exact ⟨_,rfl⟩

private def exitWrites (g : Env) (d : Proc) (args : List Nat) (ok : Bool) :=
  (preparedWrites g d args ok).val

@[csimp] private theorem callWrites_eq : callWrites = exitWrites := by
  funext g d args ok
  exact (preparedWrites g d args ok).property.symm

/-- A lent scalar or fixed array needs a retained input with a checked read permission. -/
abbrev FormalAccess (g : Env) (f : Frame) (q : Proc) (args : List Nat) (i : Nat) (s : Slot) :=
  s.ty.isBorrowed = false → Available f i
    (if args.head? = some i then ChildLoans.callWindows? g.caller q args else none) ∨
    ScalarInputs.readsLent g.caller q (g.ty i) s

def Formal (g : Env) (f : Frame) (q : Proc) (args : List Nat) (i : Nat) (s : Slot) : Prop :=
  Holds f i s.live ∧
  FormalAccess g f q args i s ∧
  (s.ty.isExclusiveView → ∀ h ∈ f.toList.zipIdx, i ∈ h.1.parents →
    ∃ a ∈ args.zip q.args, a.1 = h.2 ∧ a.2.live ∧ a.2.ty.mutablePosition g.records) ∧
  ∀ src ∈ (formalRoots q args s).toList,
    if s.ty.isBorrowed then From g f i src
    else g.roots i = some src ∧ (s.live → f[i]? = some (.loan src))

instance : Decidable (Formal g f q args i s) := by unfold Formal; infer_instance

/-- Pass both readers to the batch so each argument reuses the same ordinals. -/
private def decideFormals (g : Env) (f : Frame) (q : Proc) (args : List Nat)
    (names : {read // read = g.roots}) (actual : {read // read = formalRoots q args}) :
    Decidable (∀ pair ∈ args.zip q.args, Formal g f q args pair.1 pair.2) := by
  let roots := deferredIndex fun _ => SlotState.loanRoots f args
  letI := decideAvailable f ⟨fun i => roots.get.contains i⟩ rfl
  letI : ∀ i s, Decidable (Formal g f q args i s) := by
    intro i s
    unfold Formal From
    rw [← names.property, ← actual.property]
    infer_instance
  infer_instance

abbrev placeOverlap := Check.overlaps

theorem partition_slot {s : Frame} {a : Nat} (h : s[a]! matches .partitioned ..) : (s[a]? matches some (.partitioned ..)) := by
  cases eq : s[a]? <;> simp only [getElem!_def,eq] at h
  · contradiction
  rename_i val
  cases val <;> first | contradiction | rfl

def partitioned (g : Env) : Op → Bool
  | .pack a ids | .unpack a ids => Check.partition g.slot a ids
  | _ => false

def restoresLoan (op : Op) := op matches .restore ..

def Access (g : Env) (f : Frame) (op : Op) (role : IR.Role) (i : Nat) : Prop :=
  let live := Holds f i true
  let new := forgettable (g.slot i) ∨ Holds f i false
  let inPlace := partitioned g op
  let scopedRead := match op with
    | .reverseRange a s n => (ChildLoans.window? g.caller a s n).map List.singleton
    | _ => none
  match role with
  | .read | .address => live
  | .update => live ∧ Available f i scopedRead
  | .take => live ∧ (inPlace ∨ Available f i)
  | .write =>
    if restoresLoan op then live
    else (inPlace ∨ Available f i) ∧ (new ∨ (inPlace ∧ (f[i]? matches some (.partitioned ..))))
  | .clear => (op matches .endLoans _) ∨ (forgettable (g.slot i) ∧ Available f i)
  | .actual => True

instance : Decidable (Access g f op role i) := by cases role <;> unfold Access <;> infer_instance

def CanBorrow (f : Frame) (root : Roots) : Prop :=
  match root with
  | .exact i (some (.range r)) => r.available f i
  | _ => Available f root.first

instance : Decidable (CanBorrow f root) := by unfold CanBorrow; split <;> infer_instance

def ExclusiveReads (g : Env) (f : Frame) (op : Op) : Prop :=
  restoresLoan op ∨ ∀ h ∈ f.toList.zipIdx, (g.ty h.2).isExclusiveView →
    ∀ a ∈ (operands op).1, (a.1 matches .read | .update | .address | .actual) → a.2 ∈ h.1.parents → op.projectsApart a.2 h.1

/-- A place that may change must be available and disjoint from the
    other operands. Admission and typing supply their own overlap test. -/
def PlaceAccess (overlap : Nat → Nat → Bool) (op : Op) (available : Nat → Prop) : Prop :=
  let ops := (operands op).1
  ∀ a ∈ ops, (a.1 matches .read | .address) = false →
    (∀ b ∈ ops, overlap a.2 b.2 = false) ∧ available a.2

@[inline] instance decidePlaceAccess [DecidablePred available] : Decidable (PlaceAccess overlap op available) := by
  unfold PlaceAccess; infer_instance

def SeparatePlaces (g : Env) (f : Frame) (op : Op) : Prop :=
  partitioned g op ∨ !g.slots.any (·.placeHome.isSome) ∨
    let overlap := placeOverlap (Slot.addresses g.slots)
    PlaceAccess overlap op fun a => ∀ t ∈ f.toList, ∀ i ∈ t.parents, overlap a i = false

/-- Reuse the worker's place tree across instructions. Its lookup
    agrees with prefix overlap on the independently stated addresses. -/
instance : Decidable (SeparatePlaces g f op) := by
  unfold SeparatePlaces
  refine @instDecidableOr _ _ inferInstance ?_
  let places := g.places.get
  rw [←Check.Places.ofSlots_isSome,←places.property]
  cases hit : places.val with
  | none => exact isTrue (.inl rfl)
  | some ps =>
    have same : ps.overlaps = placeOverlap (Slot.addresses g.slots) :=
      funext fun _ => funext fun _ => Check.Places.overlaps_eq (places.property.symm.trans hit)
    simp only [Option.isSome_some,Bool.not_true,Bool.false_eq_true,false_or,←same]
    refine @decidePlaceAccess _ _ _ ?_
    intro a
    exact decidable_of_iff (f.all fun t => t.parents.all fun i => !ps.overlaps a i)
      (by rw [Array.all_eq_true_iff_forall_mem]; simp)

def Separates (g : Env) (f : Frame) (op : Op) : Prop := ExclusiveReads g f op ∧ SeparatePlaces g f op

instance : Decidable (ExclusiveReads g f op) := by
  unfold ExclusiveReads
  refine @instDecidableOr _ _ inferInstance ?_
  refine @decideIndexed _ f _ ?_
  intro pair
  if empty : pair.1.parents.isEmpty then
    exact isTrue (by simp [List.isEmpty_iff.mp empty])
  else infer_instance

instance : Decidable (Separates g f op) := by unfold Separates; infer_instance

def cleanSlot (g : Env) (i : Nat) :=
  ValueInputs.clears (ValueInputs.retained g.caller i) (g.ty i)

/-- An instruction that creates a loan retains its immediate source. -/
def loanSource (op : Op) (ty : Ty := .word) : Option Roots := match op with
  | .host (.shareBytes _ h) => some (.exact h none)
  | .host (.table _ home rows) => some (LoanOrigin.choices home rows none)
  | .host (.get _ a _) => if ty == .bytes then some (.exact a none) else none
  | .openSpan _ a .. | .openSlice _ a .. | .borrowCell _ a .. | .compactLast _ a
  | .object (.reborrow _ a)
  | .lend _ a .. | .object (.view _ a ..) | .caseOf a _ _ true => some (.exact a none)
  | .object (.project _ a _ pr) => some (.exact a (some (.range pr.range)))
  | .borrow _ a path => some (.exact a path.loanField)
  | .openWindow w => some (.exact w.source none)
  | .destination (.claim _ view _) => some (.exact view none)
  | _ => none

def writeRoots (g : Env) (op : Op) (dst : Nat) : Option Roots :=
  match op with
  | .unpack a _ | .caseOf a _ _ false => if (g.ty dst).isLoan then g.roots a else none
  | _ => loanSource op (g.ty dst)

def writeState (g : Env) (op : Op) (dst : Nat) : SlotState := Id.run do
  if let .openSlice _ a start count := op then
    if (g.roots dst).isNone then
      if let some first := ChildLoans.window? g.caller a start count then return .child a first
  if let some src := writeRoots g op dst then return issued g dst src
  return (g.roots dst).elim .live .loan

theorem writeState_occupied (g : Env) (op : Op) (i : Nat) : occupied (writeState g op i) := by
  have loan (src) : occupied (issued g i src) := by unfold issued; split <;> rfl
  have home : occupied ((g.roots i).elim .live .loan) := by cases g.roots i <;> rfl
  unfold writeState
  repeat' first | rfl | exact home | apply loan | split | dsimp only

/-- An unpack takes just its record. Owning and scoped partitions
    continue to retain the original parents after that take. -/
def retainedPartition (g : Env) (op : Op) : Option (Nat × Bool) := do
  let .unpack a _ := op | none
  guard (partitioned g op)
  let .named n _ := g.ty a | none
  let r ← g.record n
  guard (Check.keepsOwner r || r.isScoped)
  return (a,Check.keepsOwner r)

def takeState (g : Env) (f : Frame) (op : Op) : SlotState :=
  match retainedPartition g op with
  | none => .vacant
  | some (i,resource) => .partitioned ((List.range f.size).filter (f[i]?.getD .vacant).parents.contains) resource

/-- The frame rule copies the incoming state outside explicit writes.
    Primitive refusal has no writes. Calls use both declared exits. -/
def updates (g : Env) (f : Frame) (op : Op) (ok : Bool) : List (Nat × SlotState) :=
  match op with
  | .call name _ args _ =>
    callWrites g ((g.callee name).getD default) args ok
  | .restore .. => []
  | .bank .cleanup => if ok then ((List.range f.size).filter (cleanSlot g)).map (·,.vacant) else []
  | _ => if !ok then [] else (operands op).1.filterMap fun (role,i) =>
    match role with
    | .write => some (i,writeState g op i)
    | .take => some (i,takeState g f op)
    | .clear => some (i,.vacant)
    | _ => none

def result (g : Env) (f : Frame) (op : Op) (ok : Bool) :=
  (updates g f op ok).foldl (fun a (i,v) => a.setIfInBounds i v) f

private theorem partition_nominal (h : retainedPartition g op = some (i,r)) : (g.ty i).isLoan = false := by
  unfold retainedPartition at h
  split at h <;> try contradiction
  rename_i a slots
  cases t : g.ty a <;> simp [t,Option.bind_eq_some] at h
  obtain ⟨_,_,_,_,eq,_⟩ := h
  rw [← eq,t]; rfl

theorem Fits.get (fit : Fits g a b) (i : Nat) : Weakens (g.slot i) (a[i]?.getD .vacant) (b[i]?.getD .vacant) := by
  by_cases valid : i < g.slots.size
  · exact fit.2.2 _ (List.mem_range.mpr valid)
  left; rw [getElem?_neg a i (by rw [fit.1]; exact valid),getElem?_neg b i (by rw [fit.2.1]; exact valid)]

theorem takeState_empty (g : Env) (f : Frame) (op : Op) : occupied (takeState g f op) = false := by
  unfold takeState
  split <;> rfl

theorem takeState_vacant (h : ∀ a ids, op ≠ .unpack a ids) : takeState g f op = .vacant := by
  have absent : retainedPartition g op = none := by
    unfold retainedPartition
    split <;> first | rfl | exact (h _ _ rfl).elim
  rw [takeState, absent]

theorem takeState_partition (part : (takeState g f (.unpack i ids) matches .partitioned ..)) :
    (g.ty i).isWindow = false := by
  unfold takeState at part
  cases kept : retainedPartition g (.unpack i ids) with
  | none => rw [kept] at part; contradiction
  | some v =>
    obtain ⟨j, resource⟩ := v
    unfold retainedPartition at kept
    cases ty : g.ty i <;> simp [ty, Option.bind_eq_some] at kept
    rfl

private theorem taken_eq (fit : Fits g a b) : takeState g a op = takeState g b op := by
  unfold takeState
  cases part : retainedPartition g op with
  | none => rfl
  | some x =>
    obtain ⟨i,r⟩ := x
    have fixed := partition_nominal part
    have same : (a[i]?.getD .vacant).parents = (b[i]?.getD .vacant).parents := by
      rcases fit.get i with eq | ⟨_,eq,no⟩ | ⟨_,loan,_⟩
      · rw [eq]
      · rw [no,eq]; rfl
      · exact (Bool.noConfusion (fixed.symm.trans loan))
    simp only [fit.1,fit.2.1,same]

theorem Fits.writes (fit : Fits g a b) : updates g a op ok = updates g b op ok := by
  unfold updates
  split
  · rfl
  · rfl
  · rw [fit.1,fit.2.1]
  · simp only [taken_eq fit]

/-- A tagged payload uses its variant's exact anchor. A field of an
    ordinary record may instead refer to a projection through the anchor. -/
def directParent (r : Record) := !r.cases.isEmpty || r.anchorField.isNone

/-- Bind each nested position to its own field role, or to the declared
    projection through the wrapper's single parent. -/
def Position (g : Env) (f : Frame) (wrapper field child : Nat) (src : Roots) : Prop :=
  Found ((g.roots child).bind LoanOrigin.exact?) fun own =>
    Found (match g.ty wrapper with | .named n _ => g.record n | _ => none) fun r =>
    Found (r.fieldOrigin? field src) fun parent =>
      if directParent r then own = parent
      else Found (r.rootProjection? g.records) fun ix => f[own]? = some (.borrowed parent (some (.member ix.1)))

instance : Decidable (Position g f w i j src) := by unfold Position; infer_instance

def Product (g : Env) (f : Frame) (a : Nat) (ids : List Nat) (packing : Bool) : Prop :=
  ∀ src ∈ (g.roots a).toList,
    (∀ parent ∈ src.roots, Holds f parent true ∧ parent ∉ ids) ∧
    (!packing → f[a]? = some (.loan src)) ∧
    ∀ pair ∈ ids.zipIdx, let i := pair.1
      if (g.ty i).isLoan then packing → CoveredBy (fun i => (g.ty i).isLoan) f src.roots i
      else (g.roots i).isSome → Position g f a pair.2 i src ∧
        (packing → f[i]? = (g.roots i).map SlotState.loan)

instance : Decidable (Product g f a ids pack) := by unfold Product; infer_instance

def MutableAccess (g : Env) (f : Frame) (op : Op) (dst : Nat) : Prop :=
  (g.ty dst).mutablePosition g.records →
    (partitioned g op ∧ (f[dst]? matches some (.partitioned ..))) ∨
      ∀ src ∈ (g.roots dst).toList,
        ScopedRecords.canPackMutable ((result g f op true).setIfInBounds dst .vacant) g.slot dst src.first

instance : Decidable (MutableAccess g f op dst) := by unfold MutableAccess; infer_instance

def Obligations (g : Env) (f : Frame) : Op → Prop
  | .call name _ args _ => Found (g.callee name) fun q =>
      ∀ pair ∈ args.zip q.args, Formal g f q args pair.1 pair.2
  | .endLoans ids => ∀ i ∈ ids, Available (result g f (.endLoans ids) true) i
  | .bank .cleanup => ∀ i ∈ List.range f.size, cleanSlot g i → Available f i
  | .destination (.fill view ticket _) | .destination (.cancel view ticket) =>
      f[ticket]? = some (.borrowed view)
  | .move src dst => ∀ origin ∈ (g.roots dst).toList, f[src]? = some (.loan origin)
  | .object (.popPrefix _ dst) | .take _ dst | .stake _ _ dst | .compactNext _ dst | .compactNextBack _ dst => Holds f dst false
  | .hash _ a => Available f a
  | .equal a b | .compareKeys _ a b => Available f a ∧ Available f b
  | op@(.pack a ids) | op@(.inject a _ ids) => Product g f a ids true ∧ MutableAccess g f op a
  | .unpack a ids | .caseOf a _ ids false => Product g f a ids false
  | _ => True

instance : Decidable (Obligations g f op) := by
  unfold Obligations
  split
  · rename_i name ts args windows
    letI := fun q => decideFormals g f q args g.rootReader (formalReader q args)
    infer_instance
  · rename_i ids
    generalize result g f (.endLoans ids) true = after
    let roots := SlotState.loanRoots after ids
    letI := decideAvailable after roots rfl
    infer_instance
  all_goals infer_instance

def Reads (g : Env) (f : Frame) (op : Op) : Prop :=
  (∀ i ∈ (operands op).2, Holds f i true) ∧
  (∀ ref ∈ (operands op).1, Access g f op ref.1 ref.2 ∧
    ((ref.1 matches .write) → ∀ src ∈ (writeRoots g op ref.2).toList,
      From g f ref.2 src ∧ ((g.ty ref.2).isExclusiveView → CanBorrow f src))) ∧
  Separates g f op ∧ Obligations g f op

instance : Decidable (Reads g f op) := by unfold Reads; infer_instance

def Returns (g : Env) (f : Frame) (ok : Bool) : Prop :=
  ∀ pair ∈ g.slots.toList.zipIdx, let s := pair.1; let i := pair.2
    if i < g.caller.args.length then
      Holds f i (g.caller.liveOnExit ok s) ∧
      (g.caller.liveOnExit ok s → ∀ want ∈ (g.roots i).toList,
        f[i]? = some (.loan want) ∨
          (s.ty.isWindow ∧ g.windowHomes.Covers s.ty.isWindow f want.roots i ∧
            ∀ j ∈ (f[i]?.getD .vacant).parents, (g.ty j).isExclusiveView → (g.roots j).isNone))
    else forgettable s ∨ s.byteSource.isSome ∨ Holds f i false

instance : Decidable (Returns g f ok) := by
  unfold Returns Proc.liveOnExit
  generalize g.caller.args.length = arity
  generalize (if ok then g.caller.yes else g.caller.no) = mask
  let live := indexedMembers arity mask
  let names := g.rootReader
  rw [← live.property,← names.property]
  refine @decideIndexed _ g.slots _ ?_
  intro pair
  dsimp only
  split <;> infer_instance

end Vive.Core.Typing
