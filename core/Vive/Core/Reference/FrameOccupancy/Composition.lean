-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Certification
import Vive.Core.Reference.FrameOccupancy.Operations
import Vive.Core.Reference.FrameOccupancy.Guard
import Vive.Core.Reference.FrameOccupancy.Moving
import Vive.Core.Reference.Provider.Execution
import Vive.Core.Reference.ParallelReturn
import Vive.Analysis.Reachable
import Vive.Core.VacantSuffixProof
import Vive.Core.Check.Flow
import Vive.Core.Reference.FrameOccupancy.Entry

/-! Reference values and physical slot facts across ordinary calls. -/
namespace Vive.Core.Reference.FrameOccupancy.Composition
open Check

def gather {α : Type} [Inhabited α] (a : Array α) (xs : List Nat) : Array α :=
  (xs.map (fun i => a[i]!)).toArray

theorem Matches.gathered (seen : Matches records args a s) (xs : List Nat) :
    Matches records args (gather a xs) (gather s xs) := by
  refine ⟨by simp [Composition.gather], fun j => ?_⟩
  simp only [Composition.gather,Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,
    List.getElem?_toArray,List.getElem?_map]
  cases xs[j]? with
  | none => trivial
  | some i => simpa [Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?] using seen.slot i

theorem Matches.views (seen : Matches records args a s) (views : List (Nat × ByteView))
    (typed : ∀ i ∈ views.map Prod.fst, a[i]! = Fact.bytes) :
    Matches records args a (restoreParents views s) := by
  induction views generalizing s with
  | nil => exact seen
  | cons v rest ih =>
    obtain ⟨i,view⟩ := v
    have byte := typed i List.mem_cons_self
    apply ih (s := s.set! i (some (.byteView view))) _ (fun j hit => typed j (.tail _ hit))
    refine ⟨by simp [Array.set!_eq_setIfInBounds,seen.size], fun j => ?_⟩
    by_cases same : i = j
    · subst j
      rw [byte]
      have inside : i < s.size := by
        rw [← seen.size]
        by_cases h : i < a.size
        · exact h
        · rw [getElem!_neg a i h] at byte; contradiction
      exact ⟨view,by simp [CallInventory.value_eq_join,Array.set!_eq_setIfInBounds,inside],Resources.admits_all _⟩
    · simpa [CallInventory.value_eq_join,Array.set!_eq_setIfInBounds,same] using seen.slot j

private def Basis.actual (actuals : Facts) : Basis → Option (List Basis)
  | .root i => actuals[i]!.root
  | .payload i => actuals[i]!.payload

private def Fact.subst (actuals : Facts) : Fact → Fact
  | .input j _ => actuals[j]!
  | .loan needs shape => Fact.relate (Basis.collect (Basis.actual actuals) needs) shape
  | other => other

private theorem Fact.subst_holds (seen : Matches records args actuals values)
    (returned : Fact.Holds records values v f) : (f.subst actuals).Holds records args v := by
  cases f <;> try exact returned
  case input j _ => rw [returned.1]; exact seen.slot j
  case loan needs shape =>
    obtain ⟨child,rfl,typed,path⟩ := returned
    apply Fact.related typed
    intro _ collected base valid
    apply path base
    intro b mem
    obtain ⟨_,which,sources⟩ := Sources.collected collected valid mem
    cases b with
    | root i => exact fun _ hit => Fact.earlier (hit ▸ seen.slot i) which sources
    | payload i => exact fun _ hit => Fact.linked (hit ▸ seen.slot i) which base sources

/-- Read every substituted origin from the pre-call frame. Apply physical
    return writes in declaration order, even if actual arguments repeat. -/
def resume (a : Facts) (xs : List Nat) (out : Facts) : Facts :=
  let input := gather a xs
  xs.zipIdx.foldl (fun f (i,j) => f.set! i (out[j]!.subst input)) (clear a xs)

theorem Matches.resume (seen : Matches records args a s) (xs : List Nat)
    (entered : Matches records args (gather a xs) values) (done : Matches records values out returned) :
    Matches records args (resume a xs out) (restoreArgs (moveArgs s xs) xs returned) := by
  have applyWrites {f : Facts} {slots : Slots} (writes : List (Nat × Nat)) (before : Matches records args f slots) :
      Matches records args (writes.foldl (fun frame (i,j) => frame.set! i (out[j]!.subst (gather a xs))) f)
        (writes.foldl (fun frame (i,j) => frame.set! i returned[j]!) slots) := by
    induction writes generalizing f slots with
    | nil => exact before
    | cons pair tail ih =>
      obtain ⟨i,j⟩ := pair
      exact ih (before.put i (Fact.subst_holds entered (done.slot j)))
  exact applyWrites xs.zipIdx (seen.clear xs)

/-- The plain product arity used by the worker capture analysis. -/
def productSize (records : List Record) : Ty → Option Nat
  | .array n _ => some n
  | .named name _ => do
    let r ← records.find? (·.name == name)
    if r.isHostOwned || r.isHostView || !r.cases.isEmpty then none else some r.fields.length
  | _ => none

structure Inputs [Resources] (records : List Record) (d : Proc) (args : Slots) : Prop where
  arity : args.size = d.args.length
  present : ∀ (i : Nat) (slot : Slot), d.args[i]? = some slot → args[i]?.join.isSome = slot.live
  views : ∀ (i : Nat) (a : Slot), d.args[i]? = some a → a.live = true →
    a.ty.isByteView = true → ∃ v, args[i]! = some (.byteView v)
  stored : ∀ (i : Nat) (a : Slot), d.args[i]? = some a → a.live = true →
    ∃ v, args[i]! = some v ∧ Shaped records (layout records a.ty) v

theorem Inputs.bytes [Resources] (h : Inputs records d args) : ByteInputs d args := by
  intro i slot found bytes live
  obtain ⟨v,hv⟩ := h.views i slot found live (by rw [bytes]; rfl)
  rw [CallInventory.value_eq_join] at hv
  cases val : args[i]? <;> simp_all

def Fits (records : List Record) (d : Proc) (actuals : Facts) : Prop :=
  actuals.size = d.args.length ∧ ∀ i : Fin d.args.length,
    actuals[i.val]!.present = some d.args[i].live ∧
    (d.args[i].live = true → d.args[i].ty.isByteView = true → actuals[i.val]! = .bytes) ∧
    (d.args[i].live = true → actuals[i.val]!.fits (layout records d.args[i].ty))

private instance (d : Proc) (a : Facts) : Decidable (Fits records d a) := by unfold Fits; infer_instance

theorem Matches.inputs (seen : Matches records args actuals values) (valid : Fits records d actuals) :
    Inputs records d values := by
  refine ⟨seen.size.symm.trans valid.1, ?_, ?_, ?_⟩
  · intro i slot atI
    obtain ⟨inside,rfl⟩ := List.getElem?_eq_some_iff.mp atI
    rw [← CallInventory.value_eq_join]
    exact Fact.occupied (seen.slot i) (valid.2 ⟨i,inside⟩).1
  · intro i slot atI live bytes
    obtain ⟨inside,rfl⟩ := List.getElem?_eq_some_iff.mp atI
    have item := seen.slot i
    rw [(valid.2 ⟨i,inside⟩).2.1 live bytes] at item
    obtain ⟨v,h,_⟩ := item
    exact ⟨v,h⟩
  · intro i slot atI live
    obtain ⟨inside,rfl⟩ := List.getElem?_eq_some_iff.mp atI
    exact Fact.shaped (seen.slot i) ((valid.2 ⟨i,inside⟩).2.2 live)

def initial (records : List Record) (d : Proc) (s : Live) : Facts :=
  Array.ofFn fun i : Fin s.size => match s[i].present with
    | none => .unknown
    | some false => .vacant
    | some true => if i.val < d.args.length then
        let shape := layout records d.args[i.val]!.ty
        if d.args[i.val]!.ty matches .ref _ | .slice _ then .input i shape
        else if d.args[i.val]!.ty matches .named .. then .loan [.payload i] shape
        else Fact.store shape
      else .bytes

theorem Matches.initial {live : Live} (inputs : Inputs records proc.decl args) (entered : Realizes live (entrySlots proc args)) :
    Matches records args (initial records proc.decl live) (entrySlots proc args) := by
  refine ⟨by simp [Composition.initial,entered.size_eq], fun i => ?_⟩
  by_cases inside : i < live.size
  · rw [getElem!_pos (Composition.initial records proc.decl live) i (by simpa [Composition.initial] using inside)]
    simp only [Composition.initial,Array.getElem_ofFn,Fin.getElem_fin]
    have atSlot := entered.present i live[i] (getElem?_pos live i inside)
    rw [← CallInventory.value_eq_join] at atSlot
    cases known : live[i].present with
    | none => trivial
    | some b =>
      have occupied := atSlot b known
      cases b with
      | false => simpa [Fact.Holds] using occupied
      | true =>
        by_cases formal : i < proc.decl.args.length <;> simp only [formal,ite_true,ite_false]
        · have same : (entrySlots proc args)[i]! = args[i]! := by
            simp only [CallInventory.value_eq_join,entrySlots,Array.getElem?_append_left (inputs.arity.symm ▸ formal)]
          rw [getElem!_pos proc.decl.args i formal]
          have found := getElem?_pos proc.decl.args i formal
          have live := inputs.present i _ found
          rw [← CallInventory.value_eq_join, ← same,occupied] at live
          obtain ⟨v,here,shape⟩ := inputs.stored i _ found live.symm
          have carried : Fact.Holds records args (entrySlots proc args)[i]!
              (.loan [.payload i] (layout records proc.decl.args[i].ty)) :=
            ⟨v,same.trans here,shape,fun _ valid => valid (.payload i) (by simp) v here⟩
          by_cases ref : (proc.decl.args[i].ty matches .ref _ | .slice _) = true
          · simp only [ref,if_true]; exact ⟨same,v,same.trans here,shape⟩
          simp only [ref]
          by_cases rec_ : (proc.decl.args[i].ty matches .named ..) = true
          · simpa [rec_] using carried
          · simp only [rec_,same,here]; exact Fact.stored shape
        · have past : args.size ≤ i := by rw [inputs.arity]; omega
          have within : i < (entrySlots proc args).size := entered.size_eq.symm ▸ inside
          have valid : i - args.size < proc.decl.locals.length := by
            simp only [entrySlots,Array.size_append,Array.size_map,List.size_toArray] at within
            omega
          let s := proc.decl.locals[i-args.size]
          have actual : (entrySlots proc args)[i]! = (s.byteSource.bind (initialView args)).map Value.byteView := by
            rw [CallInventory.value_eq_join,entrySlots,Array.getElem?_append_right past,Array.getElem?_map,
              List.getElem?_toArray,getElem?_pos proc.decl.locals _ valid]
            rfl
          rw [actual] at occupied ⊢
          cases h : s.byteSource.bind (initialView args) with
          | none => simp [h] at occupied
          | some v => exact ⟨v,rfl,Resources.admits_all _⟩
  · rw [getElem!_neg (Composition.initial records proc.decl live) i (by simpa [Composition.initial] using inside)]
    trivial

/-- Byte-view grants use the separate descriptor and backing rules.
    This proof traces typed loans through a product or variant. -/
def carries (d : Proc) (s : Slot) (j : Nat) : Bool :=
  (s.ty matches .named ..) && (d.args[j]?.any fun arg => arg.ty matches .ref _ | .slice _)

/-- An initially live unscoped reference is returned unchanged. An exact
    reference result denotes a projection from its declared entry argument. -/
def occupied (records : List Record) (d : Proc) (slot : Slot) (i : Nat) (root : Option Nat) : Fact :=
  if slot.ty matches .ref _ | .slice _ then
    match root with
    | some j => .loan (bases records d j) (layout records slot.ty)
    | none => if slot.live then .input i (layout records slot.ty) else Fact.store (layout records slot.ty)
  else if slot.ty.isByteView then .bytes
  else match root with
    | some j => if carries d slot j && !plain records (layout records slot.ty) then
        .loan (bases records d j) (layout records slot.ty)
      else Fact.store (layout records slot.ty)
    | none => Fact.store (layout records slot.ty)

theorem occupied_kind (slot : Slot) (i : Nat) (root : Option Nat) :
    (occupied records d slot i root).kind = some (layout records slot.ty) := by
  have store (k : Layout) : (Fact.store k).kind = some k := by cases k <;> rfl
  unfold occupied
  cases root <;> cases slot.ty <;>
    simp only [Ty.isByteView, Bool.false_eq_true, ↓reduceIte, Bool.false_and,
      Bool.true_and, apply_ite Fact.kind, store, ite_self] <;>
    simp only [Fact.kind, ite_self] <;> rfl

private theorem occupied_present (slot : Slot) (i : Nat) (root : Option Nat) :
    (occupied records d slot i root).present = some true := by
  unfold occupied
  cases root <;> simp only [apply_ite Fact.present,Fact.store_present] <;> simp only [Fact.present,ite_self]

/-- A borrowed local can name another local. Follow the whole chain to
    an unchanged incoming shared descriptor, if one exists. -/
private def original (d : Proc) (s : Live) : Nat → Nat → Option Nat
  | 0, _ => none
  | fuel+1, i => match s[i]!.origin? with
    | some next => original d s fuel next
    | none => do
      let a ← d.args[i]?
      guard (a.live && (a.ty matches .ref _ | .slice _))
      return i

private def observed (records : List Record) (d : Proc) (s : Live) : Facts :=
  let slots := d.slots.toArray
  Array.ofFn fun i : Fin s.size => match s[i].present with
    | none => if s[i] matches .partitioned .. then .vacant else .possible (layout records slots[i.val]!.ty)
    | some false => .vacant
    -- A loan rooted in a temporary retains its shape without claiming
    -- a projection from an immutable entry argument.
    | some true => occupied records d slots[i.val]! i (s[i].origin?.bind (original d s s.size))

def result (records : List Record) (d : Proc) (ok : Bool) (i : Nat) (arg : Slot) : Fact :=
  if d.liveOnExit ok arg then occupied records d arg i (arg.exactRoot?.bind fun name => (slotIndex d name).toOption)
  else .vacant

private def localOutput (records : List Record) (s : Slot) : Fact :=
  let optional := Fact.possible (layout records s.ty)
  if (s.canForget || s.byteSource.isSome) && Ownership.disposable records optional then optional else .vacant

def outputs (records : List Record) (d : Proc) (ok : Bool) : Facts :=
  Array.ofFn (fun i : Fin d.args.length => result records d ok i d.args[i]) ++
    d.locals.toArray.map (localOutput records)

def Outputs (records : List Record) (d : Proc) (args : Slots) (ok : Bool) (slots : Slots) :=
  Matches records args (outputs records d ok) slots

def Supply (records : List Record) : Provider.Supply := fun d args ok slots =>
  Inputs records d args → Outputs records d args ok slots

theorem Outputs.ofFormals (empty : d.locals = []) (size : slots.size = d.args.length)
    (formals : ∀ (i : Nat) a, d.args[i]? = some a → (result records d ok i a).Holds records args slots[i]!) :
    Outputs records d args ok slots := by
  refine ⟨by simp [outputs,empty,size],fun i => ?_⟩
  by_cases inside : i < d.args.length
  · rw [getElem!_pos (outputs records d ok) i (by simpa [outputs,empty] using inside)]
    simpa [outputs,empty,inside] using formals i _ (getElem?_pos d.args i inside)
  · rw [getElem!_neg (outputs records d ok) i (by simpa [outputs,empty] using inside)]
    trivial

structure Returned (d : Proc) (args : Slots) (ok : Bool) (slots : Slots) : Prop where
  size : slots.size = d.slots.length
  present : ∀ (i : Nat) (a : Slot), d.args[i]? = some a → slots[i]?.join.isSome = d.liveOnExit ok a
  vacant : ∀ (j : Nat) (s : Slot), d.locals[j]? = some s → s.canForget = false →
    s.byteSource.isSome = false → slots[d.args.length+j]?.join = none
  preserved : ∀ (i : Nat) (a : Slot) t, d.args[i]? = some a → a.ty = .ref t → a.origins = none →
    a.live = true → d.liveOnExit ok a = true → slots[i]?.join = args[i]?.join
  slice : ∀ (i : Nat) (a : Slot) t, d.args[i]? = some a → a.ty = .slice t → a.origins = none →
    a.live = true → d.liveOnExit ok a = true → slots[i]?.join = args[i]?.join
  origin : ∀ (i : Nat) (a : Slot) t name j, d.args[i]? = some a → a.ty = .ref t →
    a.exactRoot? = some name → slotIndex d name = .ok j → d.liveOnExit ok a = true → Anchored d args j →
    ∃ root target, args[j]?.join = some root ∧ slots[i]?.join = some (.reference target) ∧
      Projection root (.reference target)

theorem Outputs.formal (done : Outputs records d args ok slots) (found : d.args[i]? = some a) :
    (result records d ok i a).Holds records args slots[i]! := by
  obtain ⟨inside,rfl⟩ := List.getElem?_eq_some_iff.mp found
  have seen := done.slot i
  rw [getElem!_pos (outputs records d ok) i (by simp [outputs]; omega)] at seen
  simpa [outputs,inside] using seen

theorem Outputs.stored {i : Nat} (done : Outputs records d args ok slots) (found : d.args[i]? = some a)
    (retained : d.liveOnExit ok a = true) :
    ∃ v, slots[i]! = some v ∧ Shaped records (layout records a.ty) v := by
  have seen := done.formal found
  simp only [result,retained,if_true] at seen
  exact Fact.shaped seen (.inr (occupied_kind a i _))

/-- Projected fields can pass through nested anchored products and
    variants. The declaration selects the incoming source and any
    already-formed aggregates that must belong to that source. -/
theorem Outputs.aggregateOrigin {i : Nat} (done : Outputs records d args ok slots)
    (found : d.args[i]? = some a) (kind : a.ty = .named n ts) (retained : d.liveOnExit ok a = true)
    (named : a.exactRoot? = some name) (rootIndex : slotIndex d name = .ok j)
    (descriptor : carries d a j = true) (input : Anchored d args j) :
    ∃ v, slots[i]! = some v ∧ Shaped records (layout records a.ty) v ∧ Attached args[j]! v := by
  have seen := done.formal found
  simp only [result,occupied,kind,Ty.isByteView,named,Option.bind,rootIndex,Except.toOption,
    retained,descriptor,Bool.false_eq_true,if_false,if_true] at seen
  by_cases free : plain records (layout records (.named n ts)) = true
  · obtain ⟨_,here,typed⟩ := done.stored found retained
    exact ⟨_,here,typed,typed.plain (by rwa [kind])⟩
  simp only [Bool.eq_false_iff.mpr free,Bool.not_false,Bool.and_true,if_true] at seen
  obtain ⟨_,here,typed,bound⟩ := seen
  exact ⟨_,here,by simpa [kind] using typed,bound _ input.sources⟩

theorem Outputs.sliceOrigin {i : Nat} (done : Outputs records d args ok slots)
    (found : d.args[i]? = some a) (kind : a.ty = .slice t) (retained : d.liveOnExit ok a = true)
    (named : a.exactRoot? = some name) (rootIndex : slotIndex d name = .ok j) (input : Anchored d args j) :
    ∃ parent xs lo hi, args[j]! = some parent ∧ slots[i]! = some (.slice xs lo hi) ∧
      Projection parent (.slice xs lo hi) ∧ lo ≤ hi ∧ hi ≤ xs.size := by
  have seen := done.formal found
  simp only [result,occupied,kind,named,Option.bind,rootIndex,Except.toOption,retained,if_true] at seen
  obtain ⟨_,output,typed,bound⟩ := seen
  cases typed with
  | slice _ bounds =>
    obtain ⟨parent,source,path⟩ := (bound _ input.sources).path rfl
    exact ⟨parent,_,_,_,source,output,path,bounds⟩

/-- No owning occurrence can be left in a returned local. -/
theorem Outputs.free (done : Outputs records d args ok slots) (a : Ownership.Asset)
    (past : d.args.length ≤ i) : a.slot slots[i]! = 0 := by
  by_cases inside : i < slots.size
  · apply Ownership.omitted a (done.slot i)
    have here : i < (outputs records d ok).size := by rw [done.size]; exact inside
    rw [getElem!_pos _ i here]
    simp only [outputs,Array.getElem_append,Array.size_ofFn,dif_neg (Nat.not_lt_of_le past),Array.getElem_map]
    simp only [localOutput]
    split
    · rename_i valid; exact (Bool.and_eq_true_iff.mp valid).2
    · rfl
  · rw [getElem!_neg slots i inside]; rfl

theorem Outputs.returned (done : Outputs records d args ok slots) : Returned d args ok slots := by
  constructor
  · simpa [outputs,Proc.slots] using done.size.symm
  · intro i a found
    rw [← CallInventory.value_eq_join]
    refine Fact.occupied (done.formal found) ?_
    cases live : d.liveOnExit ok a <;> simp [result,live,occupied_present]; rfl
  · intro j s found ordinary literal
    obtain ⟨inside,eq⟩ := List.getElem?_eq_some_iff.mp found
    have seen := done.slot (d.args.length + j)
    rw [getElem!_pos (outputs records d ok) _ (by simp [outputs,inside])] at seen
    simpa [outputs,localOutput,Nat.add_sub_cancel_left,eq,ordinary,literal,Fact.Holds,CallInventory.value_eq_join] using seen
  · intro i a t found refType noRoot live retained
    have seen := done.formal found
    simp only [result,occupied,refType,Slot.exactRoot?,noRoot,Option.bind_none,live,retained,if_true] at seen
    simpa only [CallInventory.value_eq_join] using seen.1
  · intro i a t found sliceType noRoot live retained
    have seen := done.formal found
    simp only [result,occupied,sliceType,Slot.exactRoot?,noRoot,Option.bind_none,live,retained,if_true] at seen
    simpa only [CallInventory.value_eq_join] using seen.1
  · intro i a t name j found refType named rootIndex retained input
    have seen := done.formal found
    simp only [result,occupied,refType,named,Option.bind,rootIndex,Except.toOption,retained,if_true] at seen
    obtain ⟨_,output,typed,bound⟩ := seen
    cases typed
    obtain ⟨root,source,path⟩ := (bound _ input.sources).path rfl
    exact ⟨root,_,(CallInventory.value_eq_join args j).symm.trans source,
      (CallInventory.value_eq_join slots i).symm.trans output,path⟩

theorem Matches.realizes (seen : Matches records args (observed records d s) slots) : Realizes s slots := by
  refine ⟨by simpa [observed] using seen.size, ?_⟩
  intro i state found b known
  obtain ⟨inside,rfl⟩ := Array.getElem?_eq_some_iff.mp found
  rw [← CallInventory.value_eq_join]
  refine Fact.occupied (seen.slot i) ?_
  rw [getElem!_pos (observed records d s) i (by simp [observed,inside])]
  cases b <;> simp [observed, known, occupied_present]; rfl

/-- An ambiguous occupancy can still describe a definite storage type.
    This holds at internal PCs, not just when a procedure returns. -/
theorem Matches.typedSlot {i : Nat} {value : Value} (seen : Matches records args (observed records d s) slots)
    (held : slots[i]! = some value) : Shaped records (layout records (slotAt d i).ty) value := by
  have inside : i < (observed records d s).size := seen.size ▸ Ownership.inFrame held
  have room : i < s.size := by simpa [observed] using inside
  have here := seen.slot i
  rw [getElem!_pos (observed records d s) i inside,held] at here
  simp only [observed,Array.getElem_ofFn,Fin.getElem_fin,Check.indexedSlot] at here
  cases state : s[i].present <;> simp only [state] at here
  · split at here <;> first | contradiction | exact here _ rfl
  · rename_i b
    cases b
    · contradiction
    · obtain ⟨x,eq,typed⟩ := Fact.shaped here (.inr (occupied_kind (slotAt d i) i _))
      cases eq
      exact typed

def Windowed (records : List Record) (d : Proc) (ws : List CallWindow) (actuals : Facts) :=
  ∀ i ∈ ws.map (·.position), actuals[i]! = Fact.bytes ∧ ∀ ok : Bool, (outputs records d ok)[i]! = Fact.bytes

private instance (records d ws actuals) : Decidable (Windowed records d ws actuals) := by
  unfold Windowed; infer_instance

def Aliases (rs : List Record) (d : Proc) (row : Facts) (ids : List Nat) : Prop :=
  ids.zipIdx.Pairwise fun p q =>
    p.1 ≠ q.1 ∨ Ownership.disposable rs row[p.1]! ∧ ∀ ok : Bool, Ownership.disposable rs (outputs rs d ok)[p.2]!

private instance (rs d row ids) : Decidable (Aliases rs d row ids) := by unfold Aliases; infer_instance

inductive Step (program : Checked) (names : List String) (d : Proc) (a yes no : Facts) : Op → Prop where
  | op (computed : primitive program.records d a op = some edges) (success : Refines edges.yes yes)
      (refusal : ∀ b ∈ edges.no, Refines b no) : Step program names d a yes no op
  | call (covered : name ∈ names) (resolved : program.findProc? name = some callee)
      (inputs : Fits program.records callee.decl (gather a xs))
      (preflight : ws.isEmpty = false → Refines a no)
      (windows : Windowed program.records callee.decl ws (gather a xs))
      (aliases : Aliases program.records callee.decl a xs)
      (restore : ∀ ok : Bool, (.ret ok ∈ callee.code ∨ callee.decl.nativeLeaf.isSome) →
        Refines (resume a xs (outputs program.records callee.decl ok)) (if ok then yes else no)) :
      Step program names d a yes no (.call name tys xs ws)

def At (program : Checked) (names : List String) (d : Proc)
    (facts : Nat → Facts) (pc : Nat) : Instr → Prop
  | .jump dst => Refines (facts pc) (facts dst)
  | .step op yes no => Step program names d (facts pc) (facts yes) (facts no) op
  | .ret ok => Refines (facts pc) (outputs program.records d ok)
  | .fault => True

abbrev Rows := Array (Option Live)
def state (rows : Rows) (i : Nat) : Live := rows[i]?.join.getD #[]
def factsAt (records : List Record) (d : Proc) (rows : Rows) (i : Nat) := observed records d (state rows i)

def ready (program : Checked) (names : List String) (a : Facts) (arm : Parallel.Arm) : Bool :=
  decide (arm.name ∈ names) && (program.findProc? arm.name).any fun q =>
    q.decl.nativeLeaf.isNone && decide (Fits program.records q.decl (gather a arm.slots))

/-- Both workers capture the frame at the gate, before either returns. -/
def dispatchable (program : Checked) (names : List String) (q : CheckedProc)
    (a : Facts) (pc : Nat) : Instr → Bool
  | .step .joinStart .. =>
    match Parallel.site q pc with
    | .ok s => ready program names a s.left && ready program names a s.right
    | .error _ => true
  | _ => true

/-- A literal put into a proved vacancy cannot take the refusal edge.
    Keep the unchanged frame as the abstract refusal in that case. -/
private def impossible (v : Option (VacantSuffix.Certificate code plan)) (pc : Nat) (op : Op) : Bool :=
  if op matches .sput .. then v.any (·.provesPut pc op) else false

private def edge (v : Option (VacantSuffix.Certificate code plan)) (pc : Nat) : Instr → Instr
  | .step op y n => .step op y (if impossible v pc op then pc else n)
  | ins => ins

private theorem possible (path : Provider.History p policy supplied q start pc s)
    (raw : runOp policy s m op = .ok out) (refused : ¬ out.ok = true)
    (v : Option (VacantSuffix.Certificate q.code (CallFrame.infer p))) : impossible v pc op = false := by
  cases op <;> try rfl
  cases v with
  | none => rfl
  | some c =>
    apply Bool.eq_false_iff.mpr
    intro proved
    exact refused (c.onHistory (CallFrame.inferred_valid p) path proved raw)

private theorem observed_possible (obs : Provider.Observed d op s ok t)
    (v : Option (VacantSuffix.Certificate code plan)) : impossible v pc op = false := by cases obs <;> rfl

private theorem denied_possible (eligible : Provider.canRefuse op)
    (v : Option (VacantSuffix.Certificate code plan)) : impossible v pc op = false := by
  cases Provider.mayDeny eligible <;> rfl

private structure Body (source : Program) (program : Checked) (names : List String)
    (proc : CheckedProc) (rows : Rows) : Prop where
  flow : Check.flowStates source proc.decl proc.code program.withoutErr (CallFrame.infer program) = .ok rows
  declared : Check.checkSlotDeclarations source proc.decl = .ok ()
  start : ∃ first, proc.decl.slots.toArray.mapM (Check.entrySlot proc.decl) = .ok first ∧
    Refines (initial program.records proc.decl first) (factsAt program.records proc.decl rows 0)
  site : ∀ pc instr, proc.code[pc]? = some instr →
    (state rows pc).size = (state rows 0).size →
    At program names proc.decl (factsAt program.records proc.decl rows) pc (edge (VacantSuffix.analyze proc.code (CallFrame.infer program)) pc instr) ∧
      dispatchable program names proc (factsAt program.records proc.decl rows pc) pc instr ∧
      Ownership.safeAt program.records proc.decl (factsAt program.records proc.decl rows pc) instr

/-- The machine never changes activation size. An absent flow row cannot
    describe a reachable PC of a nonempty frame. -/
private theorem Body.lookup {start : Slots} (body : Body source program names proc rows)
    (entered : Matches program.records args (factsAt program.records proc.decl rows 0) start)
    (path : Provider.History program policy (Supply program.records) proc start pc slots)
    (here : Matches program.records args (factsAt program.records proc.decl rows pc) slots)
    (atPC : proc.code[pc]? = some instr) : At program names proc.decl (factsAt program.records proc.decl rows) pc (edge (VacantSuffix.analyze proc.code (CallFrame.infer program)) pc instr) :=
  (body.site pc instr atPC (here.realizes.size_eq.trans ((Provider.History.frame_size path).trans entered.realizes.size_eq.symm))).1

private theorem Body.enter (body : Body source program names proc rows) (inputs : Inputs program.records proc.decl args) :
    Matches program.records args (factsAt program.records proc.decl rows 0) (entrySlots proc args) := by
  obtain ⟨_,init,start⟩ := body.start
  exact (Matches.initial inputs
    (entry proc args init inputs.arity inputs.present inputs.bytes body.declared)).weaken start

private def Covered (source : Program) (program : Checked) (names : List String) (name : String) : Prop :=
  ∃ proc rows, program.findProc? name = some proc ∧ Body source program names proc rows

private def Supplied (p : Checked) (name : String) :=
  (p.findProc? name).any fun q => q.decl.nativeLeaf.isSome && q.code.isEmpty

/-- A separate certificate can allow supplied native returns. Such a leaf
    must have no Reference body and cannot stand in for the entry point. -/
structure Certificate (source : Program) (program : Checked) (name : String) (hosted : Bool := false) where
  names : List String
  root : name ∈ names
  bodies : ∀ child ∈ names, Covered source program names child ∨
    (hosted = true ∧ child ≠ name ∧ Supplied program child = true)

private theorem Certificate.body (cert : Certificate source program entryName hosted)
    (member : name ∈ cert.names) (resolved : program.findProc? name = some proc)
    (ordinary : hosted = false ∨ name = entryName ∨ proc.code.isEmpty = false ∨ proc.decl.nativeLeaf.isSome = false) :
    ∃ rows, Body source program cert.names proc rows := by
  rcases cert.bodies name member with ⟨_,rows,found,body⟩ | ⟨yes,other,leaf⟩
  · cases Option.some.inj (found.symm.trans resolved)
    exact ⟨rows,body⟩
  · simp only [Supplied,resolved,Option.any_some,Bool.and_eq_true] at leaf
    rcases ordinary with h | h | h | h <;> simp_all

theorem denied_edge (eligible : Provider.canRefuse op)
    (computed : primitive rs d a op = some edges) : edges.no = some a := by
  cases op <;> try contradiction
  case alloc | fromWords | joinStart => cases computed; rfl
  case reserve =>
    simp only [primitive,simple,projection,aggregate,storage,sparse,octets,growth,transfers,dense,slices,copies,variants,compact,host,objects] at computed
    split at computed <;> cases computed <;> rfl

theorem scheduled_edge (seen : Matches rs args a s) (observed : Provider.Observed d op s ok next)
    (known : primitive rs d a op = some edges) : edges.observed rs args ⟨ok,next,{}⟩ := by
  cases observed <;> cases known
  case received.refl | restored.refl => exact seen.put _ (Fact.stored .word)
  case viewed.refl | copied.refl => exact seen.put _ (Fact.stored .owner)
  case cleared.refl => exact seen.clear _
  case protocol.refl op other => cases op <;> first | contradiction | cases ok <;> first | exact seen | exact ⟨_,rfl,seen⟩
  all_goals first | exact seen | exact ⟨_,rfl,seen⟩ | cases ok <;> first | exact seen | exact ⟨_,rfl,seen⟩

private theorem Step.enters (rule : Step p names d row yes no (.call name types xs ws))
    (seen : Matches p.records args row slots)
    (found : p.procs.find? (·.decl.name == name) = some child)
    (prepared : prepareCall slots xs ws = .ok (some (actual,parents))) :
    name ∈ names ∧ Inputs p.records child.decl actual := by
  cases rule with
  | op computed => cases computed
  | call covered resolved fits _ windows _ _ =>
    rw [Checked.findProc?_eq,found] at resolved
    cases resolved
    obtain ⟨children,rfl,order,_⟩ := prepare_views prepared
    exact ⟨covered,((seen.gathered _).views children (fun i hit => (windows i (order ▸ hit)).1)).inputs fits⟩

theorem Step.resumed (rule : Step p names d row yes no (.call name types xs ws))
    (seen : Matches p.records args row slots)
    (found : Machine.findProc p name = .ok child)
    (prepared : prepareCall slots xs ws = .ok (some (actual,parents)))
    (delivered : Outputs p.records child.decl actual ok resultSlots)
    (returnable : .ret ok ∈ child.code ∨ child.decl.nativeLeaf.isSome) :
    Matches p.records args (if ok then yes else no)
      (restoreArgs (moveArgs slots xs) xs (restoreParents parents resultSlots)) := by
  cases rule with
  | op computed => cases computed
  | call _ resolved _ _ windows _ restore =>
    rw [Checked.findProc?_eq,Provider.resolved found] at resolved
    cases resolved
    obtain ⟨children,rfl,order,kept⟩ := prepare_views prepared
    have actual := (seen.gathered _).views children (fun i hit => (windows i (order ▸ hit)).1)
    have published := Matches.views delivered _ (fun i hit => (windows i (List.mem_reverse.mp (kept ▸ hit))).2 _)
    exact (seen.resume _ actual published).weaken (restore _ returnable)

private theorem fromList {p : Checked} (found : p.procs.find? (·.decl.name == name) = some child) :
    Machine.findProc p name = .ok child := by simp [Machine.findProc,Checked.findProc?_eq,found]

private theorem walk (cert : Certificate source program root hosted)
    (path : Provider.History program policy (Supply program.records) proc start pc slots)
    (body : Body source program cert.names proc rows)
    (entered : Matches program.records args (factsAt program.records proc.decl rows 0) start) :
    Matches program.records args (factsAt program.records proc.decl rows pc) slots := by
  induction path generalizing rows args with
  | entry => exact entered
  | jump prior site ih =>
    have before := ih body entered
    exact before.weaken (body.lookup entered prior before site)
  | op prior site ran ih =>
    have before := ih body entered
    cases body.lookup entered prior before site with
    | call => cases ran
    | op computed success refusal =>
      have after := primitive_sound before ran computed
      unfold Edges.observed at after
      split at after <;> rename_i ok
      · simpa only [ok,if_true] using after.weaken success
      · obtain ⟨b,edge,seen⟩ := after
        simpa only [if_neg ok, possible prior ran ok, Bool.false_eq_true, if_false] using seen.weaken (refusal b edge)
  | scheduled prior site observed ih =>
    have before := ih body entered
    cases body.lookup entered prior before site with
    | call => cases observed
    | op computed success refusal =>
      have after := scheduled_edge before observed computed
      simp only [Edges.observed] at after
      split at after <;> rename_i ok
      · simpa only [ok,if_true] using after.weaken success
      · obtain ⟨b,edge,seen⟩ := after
        simpa only [if_neg ok,observed_possible observed,Bool.false_eq_true,if_false] using seen.weaken (refusal b edge)
  | denied prior site eligible ih =>
    have before := ih body entered
    cases body.lookup entered prior before site with
    | call => cases eligible
    | op computed _ refusal =>
      simpa only [denied_possible eligible,Bool.false_eq_true,if_false] using before.weaken (refusal _ (denied_edge eligible computed))
  | windowRefused prior site _ ih =>
    have before := ih body entered
    cases body.lookup entered prior before site with
    | op computed => cases computed
    | call _ _ _ preflight _ _ _ => exact before.weaken (preflight rfl)
  | @call _ _ _ _ _ _ _ _ _ _ _ _ target ret _ _ prior site prepared found call exit ih inner =>
    have before := ih body entered
    have rule := body.lookup entered prior before site
    simp only [edge,impossible,Bool.false_eq_true,if_false] at rule
    obtain ⟨covered,actual⟩ := Step.enters rule before found prepared
    have has : target.code.isEmpty = false := by
      have inside := (Array.getElem?_eq_some_iff.mp exit).1
      change (target.code.size == 0) = false
      exact beq_eq_false_iff_ne.mpr (by omega)
    obtain ⟨_,callee⟩ := cert.body covered (by simpa using found) (.inr (.inr (.inl has)))
    have initial := callee.enter actual
    have after := inner callee initial
    have result := after.weaken (callee.lookup initial call after exit)
    simpa only [apply_ite] using Step.resumed rule before (fromList found) prepared result (.inl (Array.mem_of_getElem? exit))
  | native prior site prepared found leaf given ih =>
    have before := ih body entered
    have rule := body.lookup entered prior before site
    simp only [edge,impossible,Bool.false_eq_true,if_false] at rule
    have typed := (Step.enters rule before found prepared).2
    simpa only [apply_ite] using Step.resumed rule before (fromList found) prepared (given typed) (.inr (by simp [leaf]))

/-- All flow facts at a visited instruction refer to the arguments this
    activation received, including after nested calls and provider replies. -/
theorem suppliedHistory (cert : Certificate source program name hosted)
    (resolved : program.findProc? name = some proc) (inputs : Inputs program.records proc.decl args)
    (path : Provider.History program policy (Supply program.records) proc (entrySlots proc args) pc slots) :
    ∃ rows, Check.flowStates source proc.decl proc.code program.withoutErr (CallFrame.infer program) = .ok rows ∧
      Matches program.records args (factsAt program.records proc.decl rows pc) slots := by
  obtain ⟨rows,body⟩ := cert.body cert.root resolved (.inr (.inl rfl))
  exact ⟨rows,body.flow,walk cert path body (body.enter inputs)⟩

/-- At every visited PC of the certified entry frame, including ordinary
    returns from nested calls, the physical slots realize the flow analysis. -/
theorem history (cert : Certificate source program name)
    (resolved : program.findProc? name = some proc) (inputs : Inputs program.records proc.decl args)
    (path : History program policy proc (entrySlots proc args) pc slots) :
    ∃ rows, Check.flowStates source proc.decl proc.code program.withoutErr (CallFrame.infer program) = .ok rows ∧
      Realizes (rows[pc]?.join.getD #[]) slots := by
  obtain ⟨rows,flow,seen⟩ := suppliedHistory cert resolved inputs (Provider.History.lift path)
  exact ⟨rows,flow,seen.realizes⟩

private theorem savedEntry (cert : Certificate source program name)
    (resolved : program.findProc? name = some proc) (inputs : Inputs program.records proc.decl args)
    (saved : SavedPath program policy proc (entrySlots proc args) child start stack) :
    ∃ values rows, Body source program cert.names child rows ∧ Matches program.records values (factsAt program.records child.decl rows 0) start := by
  induction saved with
  | root =>
    obtain ⟨_,body⟩ := cert.body cert.root resolved (.inr (.inl rfl))
    exact ⟨_,_,body,body.enter inputs⟩
  | push _ prior site prepared found ih =>
    obtain ⟨_,_,body,entry⟩ := ih
    have seen := walk cert (Provider.History.lift prior) body entry
    obtain ⟨member,typed⟩ := Step.enters (body.lookup entry (Provider.History.lift prior) seen site) seen found prepared
    obtain ⟨_,callee⟩ := cert.body member (by simpa using found) (.inl rfl)
    exact ⟨_,_,callee,callee.enter typed⟩

/-- The current frame may belong to an ordinary helper. Its physical
    arguments are derived from the original caller and intervening calls. -/
theorem current (cert : Certificate source program name)
    (resolved : program.findProc? name = some proc) (inputs : Inputs program.records proc.decl args)
    (active : Current program policy proc (entrySlots proc args) frame stack) :
    ∃ rows, Check.flowStates source frame.proc.decl frame.proc.code program.withoutErr (CallFrame.infer program) = .ok rows ∧
      Realizes (rows[frame.pc]?.join.getD #[]) frame.slots := by
  obtain ⟨_,saved,path⟩ := active
  obtain ⟨_,_,body,start⟩ := savedEntry cert resolved inputs saved
  exact ⟨_,body.flow,(walk cert (Provider.History.lift path) body start).realizes⟩

private theorem suppliedEntry (cert : Certificate source program name hosted)
    (resolved : program.findProc? name = some proc) (inputs : Inputs program.records proc.decl args)
    (saved : Provider.SavedPath program policy (Supply program.records) proc (entrySlots proc args) child start stack) :
    ∃ values rows, Body source program cert.names child rows ∧ Matches program.records values (factsAt program.records child.decl rows 0) start := by
  induction saved with
  | root =>
    obtain ⟨_,body⟩ := cert.body cert.root resolved (.inr (.inl rfl))
    exact ⟨_,_,body,body.enter inputs⟩
  | push _ prior site prepared found ordinary ih =>
    obtain ⟨_,_,body,entry⟩ := ih
    have seen := walk cert prior body entry
    obtain ⟨member,typed⟩ := Step.enters (body.lookup entry prior seen site) seen found prepared
    obtain ⟨_,callee⟩ := cert.body member (by simpa using found) (.inr (.inr (.inr ordinary)))
    exact ⟨_,_,callee,callee.enter typed⟩

theorem suppliedCurrent (cert : Certificate source program name hosted)
    (resolved : program.findProc? name = some proc) (inputs : Inputs program.records proc.decl args)
    (active : Provider.Current program policy (Supply program.records) proc (entrySlots proc args) frame stack) :
    ∃ rows, Check.flowStates source frame.proc.decl frame.proc.code program.withoutErr (CallFrame.infer program) = .ok rows ∧
      Realizes (state rows frame.pc) frame.slots ∧
      ∃ values, Matches program.records values (factsAt program.records frame.proc.decl rows frame.pc) frame.slots := by
  obtain ⟨_,saved,path⟩ := active
  obtain ⟨_,_,body,start⟩ := suppliedEntry cert resolved inputs saved
  have seen := walk cert path body start
  exact ⟨_,body.flow,seen.realizes,_,seen⟩

theorem Certificate.value {root : CheckedProc} (cert : Certificate source program name hosted)
    (resolved : program.findProc? name = some root) (inputs : Inputs program.records root.decl args)
    (current : Provider.Current program policy (Supply program.records) root (entrySlots root args) frame stack)
    (read : liveAt frame.slots i = .ok v) :
    Shaped program.records (layout program.records (slotAt frame.proc.decl i).ty) v := by
  obtain ⟨_,_,_,_,seen⟩ := suppliedCurrent cert resolved inputs current
  exact Matches.typedSlot seen (source_slot read)

theorem Certificate.transfers {root : CheckedProc} (cert : Certificate source program name hosted)
    (resolved : program.findProc? name = some root) (inputs : Inputs program.records root.decl args)
    (current : Provider.Current program policy (Supply program.records) root (entrySlots root args) frame stack)
    (site : frame.proc.code[frame.pc]? = some instr) :
    ∃ rows values, Check.flowStates source frame.proc.decl frame.proc.code program.withoutErr (CallFrame.infer program) = .ok rows ∧
      Matches program.records values (factsAt program.records frame.proc.decl rows frame.pc) frame.slots ∧
      Ownership.safeAt program.records frame.proc.decl (factsAt program.records frame.proc.decl rows frame.pc) instr := by
  obtain ⟨_,saved,path⟩ := current
  obtain ⟨_,_,body,entry⟩ := suppliedEntry cert resolved inputs saved
  have seen := walk cert path body entry
  exact ⟨_,_,body.flow,seen,(body.site _ _ site (seen.realizes.size_eq.trans
    ((Provider.History.frame_size path).trans entry.realizes.size_eq.symm))).2.2⟩

/-- Recover the specific primitive transfer checked at the current PC. -/
theorem Certificate.operation {root : CheckedProc} (cert : Certificate source program name hosted)
    (resolved : program.findProc? name = some root) (inputs : Inputs program.records root.decl args)
    (current : Provider.Current program policy (Supply program.records) root (entrySlots root args) frame stack)
    (site : frame.proc.code[frame.pc]? = some (.step op yes no))
    (localOp : ∀ name types slots windows, op ≠ .call name types slots windows) :
    ∃ rows values edges, Check.flowStates source frame.proc.decl frame.proc.code program.withoutErr (CallFrame.infer program) = .ok rows ∧
      (state rows frame.pc).size = (state rows 0).size ∧
      Matches program.records values (factsAt program.records frame.proc.decl rows frame.pc) frame.slots ∧
      primitive program.records frame.proc.decl (factsAt program.records frame.proc.decl rows frame.pc) op = some edges := by
  obtain ⟨_,saved,path⟩ := current
  obtain ⟨_,_,body,entry⟩ := suppliedEntry cert resolved inputs saved
  have seen := walk cert path body entry
  cases body.lookup entry path seen site with
  | call => exact (localOp _ _ _ _ rfl).elim
  | op computed _ _ => exact ⟨_,_,_,body.flow,seen.realizes.size_eq.trans
      ((Provider.History.frame_size path).trans entry.realizes.size_eq.symm),seen,computed⟩

theorem Certificate.unpacks {root : CheckedProc} (cert : Certificate source program name hosted)
    (resolved : program.findProc? name = some root) (inputs : Inputs program.records root.decl args)
    (current : Provider.Current program policy (Supply program.records) root (entrySlots root args) frame stack)
    (site : frame.proc.code[frame.pc]? = some (.step (.unpack src ids) yes no))
    (held : liveAt frame.slots src = .ok (.record vs)) : ids.length ≤ vs.length := by
  obtain ⟨_,_,_,_,_,seen,computed⟩ := cert.operation resolved inputs current site (by simp)
  exact Nat.le_of_eq (unpack_size seen computed held)

end Vive.Core.Reference.FrameOccupancy.Composition

namespace Vive.Core.Reference.Ownership
open FrameOccupancy.Composition

/-- Count nested owners once as a frame is suspended and restored. -/
structure Capture (rs : List Record) (d : Proc) (s : Slots) (xs : List Nat)
    (actual : Slots) (parents : List (Nat × ByteView)) : Prop where
  typed : Inputs rs d actual
  entered : ∀ a : Asset, a.frame actual + a.frame (moveArgs s xs) = a.frame s
  returned : ∀ (a : Asset) {ok : Bool} {slots : Slots}, Outputs rs d actual ok slots →
    a.frame (restoreArgs (moveArgs s xs) xs (restoreParents parents slots)) = a.frame (moveArgs s xs) + a.frame slots

end Vive.Core.Reference.Ownership

namespace Vive.Core.Reference.FrameOccupancy.Composition
open Check

theorem Step.capture (step : Step p names d row y n (.call name types xs ws))
    (seen : Matches p.records args row beforeSlots) (guard : Ownership.safeOp p.records row (.call name types xs ws))
    (found : Machine.findProc p name = .ok child) (prepared : prepareCall beforeSlots xs ws = .ok (some (actual,parents))) :
    Ownership.Capture p.records child.decl beforeSlots xs actual parents := by
  cases step with
  | op computed => cases computed
  | call _ resolved fits _ windows aliases _ =>
    rw [Checked.findProc?_eq,Provider.resolved found] at resolved
    cases resolved
    have inside : ∀ i ∈ xs, i < beforeSlots.size := by
      intro i hit
      rw [← seen.size]
      exact of_decide_eq_true (List.all_eq_true.mp guard i hit)
    have arity := prepare_size prepared
    obtain ⟨children,rfl,order,kept⟩ := prepare_views prepared
    have input := seen.gathered xs
    have typed := (input.views children (fun i hit => (windows i (order ▸ hit)).1)).inputs fits
    refine ⟨typed,fun a => ?_,fun a ok slots done => ?_⟩
    · have before := a.views (gather beforeSlots xs) children (fun i hit =>
        Ownership.omitted a (input.slot i) (by rw [(windows i (order ▸ hit)).1];rfl))
      change a.frame (restoreParents children (gather beforeSlots xs)) + _ = _
      rw [before.1,gather,Ownership.Asset.gathered,Nat.add_comm]
      apply a.moveShared beforeSlots _ inside
      have aliasFree : (xs.zipIdx.map Prod.fst).Pairwise (fun i j => i ≠ j ∨ a.slot beforeSlots[i]! = 0) := by
        apply List.pairwise_map.mpr
        apply List.Pairwise.imp _ aliases
        intro p q h
        exact h.imp_right (fun good => Ownership.omitted a (seen.slot p.1) good.1)
      simpa using aliasFree
    · have restored := a.views slots parents (fun i hit =>
        Ownership.omitted a (done.slot i) (by rw [(windows i (List.mem_reverse.mp (kept ▸ hit))).2 ok]; rfl))
      have distinct : xs.zipIdx.Pairwise (fun p q => p.1 ≠ q.1 ∨ a.slot (restoreParents parents slots)[p.2]! = 0) := by
        apply List.Pairwise.imp _ aliases
        intro p q h
        exact h.imp_right (fun good => (restored.2 _).trans (Ownership.omitted a (done.slot p.2) (good.2 ok)))
      rw [a.restoreShared beforeSlots xs _ distinct inside (fun i past => by
        rw [restored.2 i]
        exact done.free a (by rw [← typed.arity,gather,arity]; exact past)),restored.1]

theorem Certificate.called {root : CheckedProc} (cert : Certificate source program entryName hosted)
    (resolved : program.findProc? entryName = some root) (inputs : Inputs program.records root.decl args)
    (current : Provider.Current program policy (Supply program.records) root (entrySlots root args) f stack)
    (site : f.proc.code[f.pc]? = some (.step (.call name types xs ws) yes no))
    (found : Machine.findProc program name = .ok child)
    (prepared : prepareCall f.slots xs ws = .ok (some (actual,parents))) :
    Ownership.Capture program.records child.decl f.slots xs actual parents := by
  obtain ⟨_,saved,path⟩ := current
  obtain ⟨_,_,body,entry⟩ := suppliedEntry cert resolved inputs saved
  have seen := walk cert path body entry
  have atSite := body.site _ _ site (seen.realizes.size_eq.trans
    ((Provider.History.frame_size path).trans entry.realizes.size_eq.symm))
  exact Step.capture atSite.1 seen atSite.2.2 found prepared

theorem Certificate.prepare {root : CheckedProc} (cert : Certificate source program entryName hosted)
    (resolved : program.findProc? entryName = some root) (inputs : Inputs program.records root.decl args)
    (current : Provider.Current program policy (Supply program.records) root (entrySlots root args) f stack)
    (site : f.proc.code[f.pc]? = some (.step (.call name types xs ws) yes no))
    (found : Machine.findProc program name = .ok child)
    (prepared : prepareCall f.slots xs ws = .ok (some (actual,parents))) :
    Inputs program.records child.decl actual :=
  (cert.called resolved inputs current site found prepared).typed

private def Certificate.restrictRoot (cert : Certificate source program name hosted)
    (member : target ∈ cert.names) (found : program.findProc? target = some child)
    (ordinary : child.decl.nativeLeaf.isSome = false) : Certificate source program target hosted := by
  refine ⟨cert.names,member,fun n hit => ?_⟩
  rcases cert.bodies n hit with localBody | ⟨enabled,_,leaf⟩
  · exact .inl localBody
  · refine .inr ⟨enabled,?_,leaf⟩
    rintro rfl
    simp_all [Supplied]

theorem Certificate.forChild {root : CheckedProc} (cert : Certificate source program entryName hosted)
    (resolved : program.findProc? entryName = some root) (inputs : Inputs program.records root.decl args)
    (current : Provider.Current program policy (Supply program.records) root (entrySlots root args) f stack)
    (site : f.proc.code[f.pc]? = some (.step (.call name types xs ws) yes no))
    (found : program.findProc? name = some child) (ordinary : child.decl.nativeLeaf.isSome = false) :
    Nonempty (Certificate source program name hosted) := by
  obtain ⟨_,saved,path⟩ := current
  obtain ⟨_,_,body,entry⟩ := suppliedEntry cert resolved inputs saved
  cases body.lookup entry path (walk cert path body entry) site with
  | op computed => cases computed
  | call member => exact ⟨cert.restrictRoot member found ordinary⟩

private theorem Certificate.worker (cert : Certificate source program name hosted)
    (seen : Matches program.records args a slots) (arm : Parallel.Arm)
    (resolved : Machine.findProc program arm.name = .ok child)
    (start : ready program cert.names a arm) :
    Inputs program.records child.decl (gather slots arm.slots) ∧
      Nonempty (Certificate source program arm.name hosted) ∧ child.decl.nativeLeaf.isSome = false := by
  have found : program.findProc? arm.name = some child := by
    simpa only [Checked.findProc?_eq] using Provider.resolved resolved
  simp only [ready,found,Option.any_some,Bool.and_eq_true,decide_eq_true_eq] at start
  obtain ⟨member,ordinary,fits⟩ := start
  have body : child.decl.nativeLeaf.isSome = false := by simpa using ordinary
  exact ⟨(seen.gathered _).inputs fits,⟨cert.restrictRoot member found body⟩,body⟩

theorem Certificate.dispatch {root : CheckedProc} (cert : Certificate source program name hosted)
    (resolved : program.findProc? name = some root) (inputs : Inputs program.records root.decl args)
    (current : Provider.Current program policy (Supply program.records) root (entrySlots root args) f stack)
    (active : Parallel.site f.proc f.pc = .ok gate)
    (lf : Machine.findProc program gate.left.name = .ok left)
    (rf : Machine.findProc program gate.right.name = .ok right) :
    Inputs program.records left.decl ((gate.left.slots.map fun j => f.slots[j]!).toArray) ∧
    Inputs program.records right.decl ((gate.right.slots.map fun j => f.slots[j]!).toArray) ∧
    Nonempty (Certificate source program gate.left.name hosted) ∧
    Nonempty (Certificate source program gate.right.name hosted) ∧
    left.decl.nativeLeaf.isSome = false ∧ right.decl.nativeLeaf.isSome = false := by
  obtain ⟨_,saved,path⟩ := current
  obtain ⟨_,_,body,entry⟩ := suppliedEntry cert resolved inputs saved
  have seen := walk cert path body entry
  have atGate := (ParallelReturn.site_calls _ _ _ active).2.1
  have both := (body.site _ _ atGate (seen.realizes.size_eq.trans
    ((Provider.History.frame_size path).trans entry.realizes.size_eq.symm))).2.1
  simp only [dispatchable,active,Bool.and_eq_true] at both
  obtain ⟨ls,lc,lo⟩ := cert.worker seen _ lf both.1
  obtain ⟨rs,rc,ro⟩ := cert.worker seen _ rf both.2
  exact ⟨ls,rs,lc,rc,lo,ro⟩

theorem suppliedReturn (cert : Certificate source program name hosted)
    (resolved : program.findProc? name = some proc) (inputs : Inputs program.records proc.decl args)
    (path : Provider.History program policy (Supply program.records) proc (entrySlots proc args) pc slots)
    (site : proc.code[pc]? = some (.ret ok)) : Outputs program.records proc.decl args ok slots := by
  obtain ⟨rows,body⟩ := cert.body cert.root resolved (.inr (.inl rfl))
  have start := body.enter inputs
  have reached := walk cert path body start
  exact reached.weaken (body.lookup start path reached site)

theorem atReturn (cert : Certificate source program name)
    (resolved : program.findProc? name = some proc) (inputs : Inputs program.records proc.decl args)
    (path : History program policy proc (entrySlots proc args) pc slots) (site : proc.code[pc]? = some (.ret ok)) :
    Returned proc.decl args ok slots :=
  (suppliedReturn cert resolved inputs (Provider.History.lift path) site).returned

/-- Any ordinary return of the actual fuel-bounded machine obeys the
    declared occupancy and reference origins, on the exit actually taken. -/
theorem returned (cert : Certificate source program name)
    (resolved : program.findProc? name = some proc) (inputs : Inputs program.records proc.decl args)
    (ran : Machine.exec program policy fuel (Machine.frame proc args) [] mem = .ok (.returned ok slots,final)) :
    Returned proc.decl args ok slots := by
  obtain ⟨_,path,site⟩ := history_of_exec ran
  exact atReturn cert resolved inputs path site

private def checkEach {P : α → Prop} (xs : List α)
    (check : (x : α) → Certification.Result (PLift (P x))) : Certification.Result (PLift (∀ x ∈ xs, P x)) := do
  match xs with
  | [] => return ⟨by simp⟩
  | x :: rest =>
    let head ← check x
    let tail ← checkEach rest check
    return ⟨List.forall_mem_cons.mpr ⟨head.down,tail.down⟩⟩

private def returns (proc : CheckedProc) (ok : Bool) :=
  proc.decl.nativeLeaf.isSome || proc.code.any fun | .ret b => b == ok | _ => false

private theorem can_return (hit : .ret ok ∈ proc.code ∨ proc.decl.nativeLeaf.isSome) : returns proc ok = true := by
  apply Bool.or_eq_true_iff.mpr
  rcases hit with returned | foreign
  · exact .inr (Array.any_eq_true'.mpr ⟨_,returned,by simp⟩)
  · exact .inl foreign

private def checkStep (program : Checked) (names : List String) (d : Proc) (a yes no : Facts)
    (op : Op) : Result (PLift (Step program names d a yes no op)) := do
  match op with
  | .call name _ xs ws =>
    if member : name ∈ names then
      match found : program.findProc? name with
      | none => throw s!"unknown callee '{name}'"
      | some callee =>
        if fits : Fits program.records callee.decl (gather a xs) then
          if preflight : ws.isEmpty = false → Refines a no then
            if windows : Windowed program.records callee.decl ws (gather a xs) then
              if restored : ∀ ok : Bool, returns callee ok = true →
                  Refines (resume a xs (outputs program.records callee.decl ok)) (if ok then yes else no) then
                if aliases : Aliases program.records callee.decl a xs then
                  return ⟨.call member found fits preflight windows aliases (fun ok hit => restored ok (can_return hit))⟩
                throw "repeated argument may carry an owner"
              throw s!"return from '{name}' does not establish the caller's frame"
            throw s!"window passed to '{name}' lacks a retained descriptor"
          throw s!"window refusal before '{name}' does not establish the caller's frame"
        throw s!"arguments to '{name}' have unproved occupancy, byte descriptor or product shape"
    throw s!"callee '{name}' is outside the inspected graph"
  | other =>
    match computed : primitive program.records d a other with
    | none => throw "unsupported primitive"
    | some edges =>
      if good : Refines edges.yes yes then
        if bad : ∀ b ∈ edges.no, Refines b no then return ⟨.op computed good bad⟩
        throw "refusal does not establish the successor frame"
      throw "success does not establish the successor frame"

def checkAt (program : Checked) (names : List String) (d : Proc)
    (facts : Nat → Facts) (pc : Nat) (instr : Instr) :
    Result (PLift (At program names d facts pc instr)) := do
  match instr with
  | .step op yes no => checkStep program names d (facts pc) (facts yes) (facts no) op
  | .ret ok =>
    if valid : Refines (facts pc) (outputs program.records d ok) then return ⟨valid⟩
    throw "return does not establish the declared occupancy or reference origin"
  | .jump dst =>
    if valid : Refines (facts pc) (facts dst) then return ⟨valid⟩
    throw "jump does not establish the successor frame"
  | .fault => return ⟨True.intro⟩

private def checkBody (source : Program) (program : Checked) (total : Std.HashSet String)
    (admitted : total = program.withoutErr) (plan : CallFrame.Plan)
    (frame : plan = CallFrame.infer program) (names : List String) (name : String) :
    Certification.Result (PLift (Covered source program names name)) := do
  let fail := Certification.Failure.mk name none
  match found : program.findProc? name with
  | none => throw (fail "missing procedure")
  | some proc =>
    if proc.decl.nativeLeaf.isSome || proc.decl.isMethod || (program.methods.lookup name).isSome then
      throw (fail "foreign or dispatched body")
    match declared : Check.checkSlotDeclarations source proc.decl with
    | .error e => throw (fail e)
    | .ok () =>
    match flow : Check.flowStates source proc.decl proc.code total plan with
    | .error e => throw (fail e)
    | .ok rows =>
    match init : proc.decl.slots.toArray.mapM (Check.entrySlot proc.decl) with
    | .error e => throw (fail e)
    | .ok first =>
    let facts := factsAt program.records proc.decl rows
    let vacancies := VacantSuffix.analyze proc.code plan
    if start : Refines (initial program.records proc.decl first) (facts 0) then
      let sites ← checkEach (List.finRange proc.code.size)
        (P := fun pc : Fin proc.code.size => (state rows pc).size = (state rows 0).size →
          At program names proc.decl facts pc (edge vacancies pc proc.code[pc]) ∧ dispatchable program names proc (facts pc) pc proc.code[pc] ∧
            Ownership.safeAt program.records proc.decl (facts pc) proc.code[pc])
        fun pc => do
          if reachable : (state rows pc).size = (state rows 0).size then
            let site ← (checkAt program names proc.decl facts pc (edge vacancies pc proc.code[pc])).mapError (Certification.Failure.mk name (some pc))
            if arms : dispatchable program names proc (facts pc) pc proc.code[pc] then
              if safe : Ownership.safeAt program.records proc.decl (facts pc) proc.code[pc] then
                return ⟨fun _ => ⟨site.down,arms,safe⟩⟩
              throw (Certification.Failure.mk name (some pc) "unsupported ownership transfer")
            throw (Certification.Failure.mk name (some pc) "joined inputs do not match the worker frames")
          else return ⟨fun same => (reachable same).elim⟩
      return ⟨⟨proc,rows,found,frame ▸ admitted ▸ flow,declared,⟨first,init,start⟩,by
        intro pc instr atPC
        obtain ⟨inside,rfl⟩ := Array.getElem?_eq_some_iff.mp atPC
        rw [← frame]
        exact sites.down ⟨pc,inside⟩ (List.mem_ofFn.mpr ⟨_,rfl⟩)⟩⟩
    throw (fail "entry requires an origin beyond argument occupancy")

/-- Direct call targets, including the calls named by a dispatch site. -/
def callees (program : Checked) (name : String) : Result (List String) := do
  let proc ← Machine.findProc program name
  return proc.code.toList.filterMap fun | .step (.call n ..) .. => some n | _ => none

/-- Only the called bodies need to be in the fragment. Resolve direct calls
    as the Reference machine does, leaving other exports unexamined. -/
def certify (source : Program) (program : Checked) (name : String) (hosted : Bool := false) :
    Certification.Result (Certificate source program name hosted) := do
  match walk : Analysis.Reachable.reachableFromRoots [name] (callees program) with
  | .error e => throw ⟨name,none,e⟩
  | .ok names =>
    let total := program.withoutErr
    let plan := CallFrame.infer program
    let all ← checkEach names (P := fun child => Covered source program names child ∨
        (hosted = true ∧ child ≠ name ∧ Supplied program child = true)) fun child => do
      if leaf : hosted = true ∧ child ≠ name ∧ Supplied program child = true then return ⟨.inr leaf⟩
      let body ← checkBody source program total rfl plan rfl names child
      return ⟨.inl body.down⟩
    have included := (Analysis.Reachable.reachableFromRoots_exact walk).2.1 name
    return ⟨names,included.mpr (.root (by simp)),all.down⟩

def certifySupplied (source : Program) (program : Checked) (name : String) :=
  certify source program name true

end Vive.Core.Reference.FrameOccupancy.Composition
