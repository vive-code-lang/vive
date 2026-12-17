-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Analysis.EraseDups
import Vive.Core.CLayout.Finite
import Vive.Core.Typing.Anchors
import Vive.Core.Typing.Delta.Inputs
import Vive.Core.Requirements.Permissions
import ViveProofs.Cost.Inline.Checked
import ViveProofs.Cost.NativeLayout.Snapshot
import ViveProofs.Cost.NativeLayout.State

/-! A checked method accepts objects, byte ranges and opaque handles for
    disposable stores and private owners. Lexical declarations distinguish vtables from C products. -/
namespace ViveProofs.Cost.NativeLayout

open Vive.Core Vive.Core.Native

open Result

def Separate (rs : List Record) := ∀ r ∈ rs, r.reprC → r.vtable = []

def referent : Ty → Ty
  | .ref e | .slice e | .view true e => e
  | t => t

def Object (rs : List Record) (t : Ty) := (ObjectShape.ofType rs t).isOk

def StoreHandle (t : Ty) (mode : MethodMode) :=
  (∃ e, t = .slots e ∨ t = .buf e) ∨
  (mode = .output ∧ ∃ e, t = .ref (.slots e) ∨ t = .ref (.buf e))

private theorem shared_store (loan : (Foreign.receiverStore? (ty,mode)).isSome) : StoreHandle ty mode := by
  unfold Foreign.receiverStore? at loan
  cases mode <;> cases ty <;> try contradiction
  rename_i elem
  cases elem <;> first | contradiction | exact .inr ⟨rfl,_,.inl rfl⟩ | exact .inr ⟨rfl,_,.inr rfl⟩

def ByteRange (t : Ty) := t.isByteView ∨ t = .slice .bytes

/-- A private carrier needs the inline fields, but a store descriptor
    has the same layout for every resident type. -/
inductive OwnerShape (rs : List Record) : Ty → Prop where
  | leaf (ok : t.isScalar || Foreign.isStore t) : OwnerShape rs t
  | array (elem : OwnerShape rs t) : OwnerShape rs (.array n t)
  | record (row : rs.find? (·.name == n) = some r) (plain : r.vtable = [])
      (fields : ∀ u ∈ (r.fieldsAt args).map Field.ty, OwnerShape rs u) : OwnerShape rs (.named n args)

theorem OwnerShape.of_header (layout : Inline.Sized rs t) (h : Foreign.headerValue rs t true) :
    OwnerShape rs t := by
  induction layout with
  | intro t _ ih =>
    obtain ⟨parts,read,all⟩ := Ty.collectParams_step (step:=Foreign.headerStep rs true) h
    cases t with
    | array n elem =>
      change Except.ok [elem] = Except.ok parts at read
      cases Except.ok.inj read
      exact .array (ih _ (.head _) (all elem (.head _)))
    | named n args =>
      cases row : rs.find? (·.name == n) with
      | none => simp [ParamStep.children,Foreign.headerStep,findDecl?_eq,row] at read
      | some r =>
        have selected {b : Bool} (got : ParamStep.children
            (fun _ => do guard b; return .fields (r.fieldsAt args)) (.named n args) = .ok parts) :
            b ∧ (r.fieldsAt args).map Field.ty = parts := by
          cases b <;> simp_all [ParamStep.children,guard,failure]
        simp only [ParamStep.children,Foreign.headerStep,findDecl?_eq,row,bind,Option.some_bind] at read
        obtain ⟨accepted,rfl⟩ := selected read
        simp only [Bool.and_eq_true,List.isEmpty_iff] at accepted
        refine .record row accepted.1.2 fun u m => ?_
        exact ih u (by simpa only [Inline.stored,findDecl?_eq,row] using m) (all u m)
    | _ => first | exact .leaf rfl | contradiction

def OwnerCarrier (t : Ty) (mode : MethodMode) (shape : Ty → Prop) :=
  ∃ elem, (((mode = .input ∨ mode = .output) ∧ t = .ref elem) ∨ t = elem) ∧ shape elem

private theorem private_carrier (hit : (Foreign.privateCarrier? find (ty,mode)).isSome) :
    OwnerCarrier ty mode (fun e => Foreign.privateCarrier? find (ty,mode) = some e ∧ referent ty = e) := by
  have present {b : Bool} {e : Ty} (yes : (if b then some e else none).isSome) :
      (if b then some e else none) = some e := by cases b <;> simp_all
  cases mode <;> cases ty <;> try contradiction
  all_goals first
    | exact ⟨_,Or.inl ⟨.inl rfl,rfl⟩,present hit,rfl⟩
    | exact ⟨_,Or.inl ⟨.inr rfl,rfl⟩,present hit,rfl⟩
    | exact ⟨_,Or.inr rfl,present hit,rfl⟩

def Boundary (rs : List Record) (t : Ty) (mode : MethodMode) :=
  StoreHandle t mode ∨ ByteRange t ∨ Foreign.sharedInterface (findDecl? rs Record.name) t ∨
    OwnerCarrier t mode (OwnerShape rs) ∨ Object rs (referent t)

def Member (rs : List Record) (m : String × MethodSlots) := ∀ x ∈ m.2, Boundary rs x.1 x.2

def Methods (rs : List Record) (r : Record) := ∀ m ∈ r.vtable, Member rs m

def Interfaces (rs : List Record) := ∀ r ∈ rs, Methods rs r

private theorem branch {b : Bool} {x y : Result Unit} (h : (if b then x else y) = .ok u) :
      (b ∧ x = .ok u) ∨ y = .ok u := by split at h <;> simp_all

/-- Disposal is checked in the declaring catalog. Only the layout transfers to other catalogs. -/
theorem admitted {types : Check.SlotChecks rs} (ok : Check.methodSlot types ty mode = .ok u) :
    (StoreHandle ty mode ∧ (ty.referent.dropParams rs).isSome) ∨
      ByteRange ty ∨ Foreign.sharedInterface types.record.val ty ∨
      OwnerCarrier ty mode (fun t => Foreign.privateCarrier? types.record.val (ty,mode) = some t ∧
        Foreign.admitsOwner rs t ∧ ¬Foreign.admitsSnapshot rs t) ∨
      Object rs (referent ty) := by
  rw [types.eq_direct] at ok ⊢
  simp only [Check.methodSlot,pure_bind] at ok
  rcases branch ok with ⟨store,ok⟩|ok
  · obtain ⟨_,_,ok⟩ := bind_ok ok
    split at ok <;> try contradiction
    refine .inl ⟨?_,by assumption⟩
    rcases Bool.or_eq_true_iff.mp store with bare | loan
    · cases ty <;> first | contradiction | exact .inl ⟨_,.inl rfl⟩ | exact .inl ⟨_,.inr rfl⟩
    · exact shared_store loan
  apply Or.inr
  rcases branch ok with ⟨rows,_⟩|ok
  · exact .inl (.inr (eq_of_beq (Bool.and_eq_true_iff.mp rows).2))
  by_cases bytes : ty.isByteView
  · exact .inl (.inl bytes)
  apply Or.inr
  by_cases handle : Foreign.sharedInterface (findDecl? rs Record.name) ty
  · exact .inl handle
  apply Or.inr
  by_cases carrier : (Foreign.privateCarrier? (findDecl? rs Record.name) (ty,mode)).isSome
  · obtain ⟨e,how,exact_,rfl⟩ := private_carrier carrier
    refine .inl ⟨_,how,exact_,?_⟩
    have approved : Foreign.admitsOwner rs (referent ty) && !Foreign.admitsSnapshot rs (referent ty) := by
      simp only [bytes,carrier,Bool.false_eq_true,↓reduceIte] at ok
      repeat' replace ok := (branch ok).resolve_left (by rintro ⟨_,bad⟩; cases bad)
      obtain ⟨_,_,ok⟩ := bind_ok ok
      exact ((branch ok).resolve_right (by intro bad; cases bad)).1
    simpa using approved
  apply Or.inr
  have shape {flag} (h : ObjectShape.allBitsValid rs (referent ty) = .ok flag) : Object rs (referent ty) := by
    obtain ⟨_,valid,_⟩ := bind_ok h
    unfold Object; rw [valid]; rfl
  simp only [bytes,handle,carrier,Bool.false_eq_true,if_false] at ok
  repeat' first | exact shape (by assumption) | obtain ⟨_,_,ok⟩ := bind_ok ok | contradiction | split at ok

private theorem scoped_param (ok : Foreign.checkProfile d rs = .ok ())
    (table : d.nativeLeaf = some (.indirect member)) (borrows : d.foreignMode.borrowsBytes)
    (arg : s ∈ d.args.drop 1) : Foreign.checkScopedParam d ({} : Check.SlotChecks rs) s = .ok () := by
  have ordinary : (d.foreignMode == .transport) = false := by
    cases h : d.foreignMode <;> first | rfl | simp [h,ForeignMode.borrowsBytes] at borrows
  simp only [Foreign.checkProfile,borrows,ordinary,table,Bool.not_true,Bool.and_false,
    Bool.false_eq_true,↓reduceIte,pure_bind] at ok
  split at ok <;> try contradiction
  exact Result.forM_ok ok arg

/-- A private reader input stays live on both exits and transfers no ownership. -/
theorem reader_input {index : RecordIndex rs} (ok : Foreign.checkProfile d rs = .ok ())
    (table : d.nativeLeaf = some (.indirect member)) (borrows : d.foreignMode.borrowsBytes)
    (arg : s ∈ d.args.drop 1) (reader : Foreign.readerInput? index.val (s.ty,s.methodMode) = some e)
    (outcome : Bool) :
    s.ty = .ref e ∧ s.methodMode = .input ∧ s.live = true ∧ d.liveOnExit outcome s = true ∧
      Foreign.takesOwner index.val (s.ty,s.methodMode) = false ∧ Foreign.editsOwner index.val s = false := by
  obtain ⟨ref,mode⟩ : s.ty = .ref e ∧ s.methodMode = .input := by
    have selected {b : Bool} {t : Ty} (hit : (if b then some t else none) = some e) : t = e := by
      cases b <;> simp_all
    cases t : s.ty <;> cases m : s.methodMode <;> rw [t,m] at reader <;> try contradiction
    exact ⟨congrArg Ty.ref (selected reader),rfl⟩
  have take_ : Foreign.takesOwner index.val (s.ty,s.methodMode) = false := by rw [ref,mode]; rfl
  have edit : Foreign.editsOwner index.val s = false := by rw [Foreign.editsOwner,mode]; rfl
  have proc := scoped_param ok table borrows arg
  simp only [Foreign.checkScopedParam,table,ref,mode,Foreign.takesOwner,Foreign.givesOwner,
    Foreign.transfersOwner,Foreign.isStore,Foreign.receiverLoan?,Bool.true_and,Bool.and_false,
    Option.isSome_none,Bool.false_eq_true,↓reduceIte] at proc
  obtain ⟨_,checked,_⟩ := bind_ok proc
  simp only [Foreign.checkedParam,ref,Ty.isByteView,Ty.byteCarrier,Foreign.param,table,borrows,
    Bool.false_and,Bool.false_eq_true,↓reduceIte,pure_bind] at checked
  split at checked <;> try contradiction
  rename_i retained
  simp only [Bool.and_eq_true] at retained
  obtain ⟨⟨live,yes⟩,no⟩ := retained
  exact ⟨ref,mode,live,by cases outcome <;> assumption,take_,edit⟩

private theorem no_transfer (slot : Ty × MethodMode) : Foreign.methodParam slot ≠ .ownerIn t := by
  unfold Foreign.methodParam
  split <;> try simp
  · split <;> simp
  · unfold Foreign.param
    split <;> try simp
    all_goals split <;> simp

/-- The worker transfers exactly the inputs classified as owners, with their declared types. -/
theorem input_transfer (find : String → Option Record) (slot : Ty × MethodMode) :
    Foreign.tableParam find slot = .ownerIn t ↔ Foreign.takesOwner find slot ∧ slot.1 = t := by
  unfold Foreign.tableParam
  split
  · rename_i _ h
    unfold Foreign.readerInput? at h
    split at h
    · change _ ↔ false = true ∧ _; simp
    · contradiction
  · split
    · split <;> simp_all [Foreign.takesOwner]
    · simp_all [Foreign.takesOwner,no_transfer]

/-- An open method takes a live owner. Its caller records a vacant
    actual on both success and refusal. -/
theorem taken_owner {index : RecordIndex rs} (ok : Foreign.checkProfile d rs = .ok ())
    (table : d.nativeLeaf = some (.indirect member)) (borrows : d.foreignMode.borrowsBytes)
    (arg : s ∈ d.args.drop 1) (taken : Foreign.takesOwner index.val (s.ty,s.methodMode)) (outcome : Bool) :
    s.live = true ∧ d.liveOnExit outcome s = false ∧ Typing.capture g d args i s outcome = some .vacant := by
  have checked_ := scoped_param ok table borrows arg
  rw [index.lookup_eq] at taken
  simp only [Foreign.checkScopedParam,table,taken,Bool.true_and,↓reduceIte] at checked_
  split at checked_ <;> try contradiction
  rename_i consumed
  simp only [Foreign.consumed,Bool.and_eq_true,Bool.not_eq_true'] at consumed
  obtain ⟨⟨live,yes⟩,no⟩ := consumed
  have vacant : d.liveOnExit outcome s = false := by cases outcome <;> assumption
  exact ⟨live,vacant,by simp [Typing.capture,vacant]⟩

private theorem unscoped (checked : Check.methodSlot ({} : Check.SlotChecks source) ty mode = .ok ())
    (plain : ty.isBorrowed = false) : ty.scopedRoots? source = none := by
  obtain ⟨direct,obj,bytes,rows⟩ : ty.referent = ty ∧ referent ty = ty ∧ ty.isByteView = false ∧ (ty == .slice .bytes) = false := by
    cases ty <;> first | contradiction | exact ⟨rfl,rfl,rfl,rfl⟩
  apply Typing.Formed.unscoped (ps:=[])
  apply (Check.validType_iff ..).mp
  simp only [Check.methodSlot,direct,bytes,rows,Bool.and_false,Bool.false_eq_true,↓reduceIte,pure_bind] at checked
  rcases branch checked with ⟨_,checked⟩|checked
  · obtain ⟨_,ok,_⟩ := bind_ok checked
    exact ok
  repeat' replace checked := (branch checked).resolve_left (by rintro ⟨_,bad⟩; cases bad)
  obtain ⟨_,ok,_⟩ := bind_ok checked
  change Check.validType (findDecl? source Record.name) [] false (referent ty) = .ok () at ok
  rwa [obj] at ok

/-- A direct owner result has no receiver loan. Its checked place is
    live on success and vacant on refusal. -/
theorem given_owner {index : RecordIndex rs} (ok : Foreign.checkProfile d rs = .ok ())
    (table : d.nativeLeaf = some (.indirect member)) (borrows : d.foreignMode.borrowsBytes)
    (arg : s ∈ d.args.drop 1) (given : Foreign.givesOwner index.val (s.ty,s.methodMode))
    (checked : Check.methodSlot ({} : Check.SlotChecks source) s.ty s.methodMode = .ok ())
    (formal : Typing.InputLaw source d s) (outcome : Bool) :
    s.origins = none ∧ s.live = false ∧ d.liveOnExit outcome s = outcome ∧
      Typing.capture g d args i s outcome = some (if outcome then .live else .vacant) := by
  obtain ⟨output,owner⟩ := Bool.and_eq_true_iff.mp given
  have noTake : Foreign.takesOwner index.val (s.ty,s.methodMode) = false := by
    cases h : s.methodMode <;> rw [h] at output <;> first | rfl | contradiction
  have value : s.ty.isBorrowed = false := by
    obtain ⟨_,owned⟩ := Bool.and_eq_true_iff.mp owner
    generalize s.ty = ty at owned ⊢
    cases ty <;> first | rfl | contradiction
  have checked_ := scoped_param ok table borrows arg
  rw [index.lookup_eq] at noTake given
  simp only [Foreign.checkScopedParam,table,noTake,given,Bool.true_and,Bool.false_eq_true,↓reduceIte] at checked_
  split at checked_ <;> try contradiction
  rename_i fresh
  simp only [Proc.isFreshSuccessResult,Bool.and_eq_true,Bool.not_eq_true'] at fresh
  obtain ⟨⟨vacant,yes⟩,no⟩ := fresh
  have unrooted : s.origins = none := by
    cases e : s.origins
    · rfl
    exact Bool.noConfusion (value.symm.trans (formal.bare (unscoped checked value) (by rw [e]; rfl)))
  cases outcome <;> simp [Typing.capture,Typing.formalRoots,Typing.origins,unrooted,vacant,yes,no,value]

theorem declared (decl : Check.checkDeclarations p locals mode = .ok rs) : Interfaces rs := by
  have layouts := Inline.declarations decl
  have order := (Check.records_checked decl).order
  obtain ⟨⟨ordered,index,checked⟩,_,rest⟩ := bind_ok decl
  obtain ⟨_,validated,_⟩ := bind_ok rest
  have eq_ : ordered = rs := Except.ok.inj (checked.order.symm.trans order)
  rw [←eq_] at layouts ⊢
  apply each (p:=Methods ordered) validated
  intro r _ _ step
  simp only [pure_bind] at step
  constructor
  · repeat' first | contradiction | obtain ⟨_,_,step⟩ := bind_ok step | split at step
    all_goals cases step;exact ⟨_,rfl⟩
  by_cases no : r.vtable = []
  · simp [Methods,no]
  have present : (!r.vtable.isEmpty) = true := by simpa using no
  simp only [present,if_true] at step
  obtain ⟨_,_,step⟩ := bind_ok step
  obtain ⟨_,_,step⟩ := bind_ok step
  cases e : r.allocator <;> simp only [e] at step
  all_goals first
    | obtain ⟨_,read,step⟩ := bind_ok step
    | split at step <;> try contradiction
      obtain ⟨_,read,step⟩ := bind_ok step
  all_goals
    rintro method hm slot hs
    have approved := admitted (Check.method_checked read hm hs)
    rw [RecordIndex.lookup_eq] at approved
    rcases approved with store | bytes | shared | ⟨e,how,_,owner,_⟩ | object
    · exact .inl store.1
    · exact .inr (.inl bytes)
    · exact .inr (.inr (.inl shared))
    · have header := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp owner).1).1
      exact .inr (.inr (.inr (.inl ⟨e,how,OwnerShape.of_header (layouts e) header⟩)))
    · exact .inr (.inr (.inr (.inr object)))

theorem checked (ok : check raw = .ok p) : Interfaces p.records := by
  obtain ⟨_,run,rfl⟩ := check_prepared ok
  obtain ⟨_,_,_,_,done⟩ := Admission.prepared_records run
  exact declared done

theorem rechecked {img : KeyLower.ConcreteImage} (ok : img.recheck = .ok p) : Interfaces p.records := by
  obtain ⟨_,run,rfl⟩ := img.recheck_prepared ok
  obtain ⟨_,_,_,_,done⟩ := Admission.prepared_records run
  exact declared done

open Vive.Analysis.Reachable in
/-- Sharing a walk keeps the same helpers, in order, even if some types lack disposers. -/
theorem withDisposers_eq (rs : List Record) (types : List Ty) (known : Ty → Bool)
    (step := Ty.dropStep rs) :
    withDisposers rs types known step = types.filter fun t => known t || (t.collectParams step).isSome := by
  unfold withDisposers
  split
  · rename_i all
    symm
    exact List.filter_eq_self.mpr fun t h => by simp [List.all_eq_true.mp all t h]
  split
  · rename_i h
    cases read : extendFromRoots types (ParamStep.children step) {} with
    | error e => simp [read, Except.isOk, Except.toBool] at h
    | ok xs =>
      obtain ⟨closed,seed⟩ := extendFromRoots_closed (by simp [Closed]) read
      symm
      apply List.filter_eq_self.mpr
      intro t m
      have valid : (t.collectParams step).isSome :=
        Ty.collectParams_iff.mpr (admits_iff_finite_solution.mpr ⟨xs.toList, by simpa using seed m, closed⟩)
      simp [valid]
  · rfl

theorem headerDisposers_eq (index : RecordIndex rs) (types : List Ty) :
    withDisposers rs types (fun _ => false) (Foreign.headerStep rs false false index) =
      types.filter (Foreign.headerValue rs) := by
  have eq : index = RecordIndex.direct rs := Subtype.ext (RecordIndex.lookup_eq index)
  rw [withDisposers_eq rs types _ _,eq]
  simp only [Bool.false_or]
  rfl

open Vive in
/-- Deduplicating method slots before projecting a type or declaration
    preserves the first occurrence of each result. -/
theorem slotDeclarations_eq [BEq α] [Hashable α] [LawfulBEq α] (methods : List (String × MethodSlots))
    (emit : Ty × MethodMode → Option α) :
    slotDeclarations (methods.flatMap Prod.snd) emit =
    (methods.flatMap fun (_,slots) => slots.filterMap emit).eraseDups := by
  rw [← List.filterMap_flatMap]
  generalize methods.flatMap Prod.snd = slots
  change (slots.eraseDups.filterMap emit).eraseDups = (slots.filterMap emit).eraseDups
  rw [← List.reverse_reverse slots]
  generalize slots.reverse = ys
  induction ys with
  | nil => rfl
  | cons x ys ih =>
    rw [List.reverse_cons,eraseDups_snoc]
    generalize ys.reverse = xs at ih ⊢
    by_cases hit : x ∈ xs
    · cases e : emit x with
      | none => simp [mem_eraseDups,hit,e,ih]
      | some v =>
        have has : v ∈ xs.filterMap emit := List.mem_filterMap.mpr ⟨x,hit,e⟩
        simp [mem_eraseDups,hit,e,ih,eraseDups_snoc,has]
    · cases e : emit x <;> simp [mem_eraseDups,hit,e,eraseDups_snoc,ih]
      rw [ih]

end ViveProofs.Cost.NativeLayout
