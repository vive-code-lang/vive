-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native
import Vive.Core.Requirements.Permissions
import ViveProofs.Execution
import ViveProofs.Packages.Enumeration

/-!
# Results of public native value calls (VC-013, S-RECORD-008)

`exportWrapper` selects the ordered result slots and renders its final
branch from a publication plan. Interpret its reads on a Reference return
frame. The worker supplies the corresponding status and slot values. The
caller supplies live, writable output pointers with the declared layout.
C lowering, cleanup and the caller's physical addresses have separate
obligations.
-/

namespace ViveProofs.ABI
open Vive.Core Native.HostABI

variable {d : Proc}

/-- Structural transfer and disposal leave no open parameter obligations.
    Each permission also holds at every resident it inspects. -/
theorem owner_duties (h : Foreign.admitsOwner rs t) :
    Foreign.headerValue rs t true ∧ ∀ k : Typing.Duty, k = .mobile ∨ k = .dispose →
      k.property.parameters rs t = some [] ∧ ∀ u, Typing.Component rs k t u → Requirements.Valid rs k u := by
  simp only [Foreign.admitsOwner,Bool.and_eq_true,beq_iff_eq] at h
  refine ⟨h.1.1,fun k role => ?_⟩
  have closed : k.property.parameters rs t = some [] := by
    rcases role with rfl | rfl
    · exact h.1.2
    · exact h.2
  refine ⟨closed,fun u path => ?_⟩
  induction path with
  | here => simp [Requirements.Valid,closed]
  | child _ actual item ih =>
    obtain ⟨_,expected,all⟩ := ih.children
    cases Option.some.inj (expected.symm.trans actual)
    exact all _ item

private theorem vacant (ok : d.hostEntryResults borrow objects = .ok xs) :
    xs = vacantParams d.args.zipIdx := by
  unfold Proc.hostEntryResults at ok
  repeat' first
    | obtain ⟨_, _, ok⟩ := Result.bind_ok ok
    | split at ok
    | contradiction
    | exact (Except.ok.inj ok).symm

private theorem live (d : Proc) (xs : List (Slot × Nat)) (out : List (Slot × Nat))
    (ok : (do
      for (s, _) in xs do
        unless d.liveOnExit true s do throw s!"value entry result '{s.name}' must be live on success"
      return xs : Result _) = .ok out) :
    out = xs ∧ ∀ x ∈ xs, d.liveOnExit true x.1 = true := by
  obtain ⟨_, checked, same⟩ := Result.bind_ok ok
  refine ⟨(Except.ok.inj same).symm, ?_⟩
  clear ok same
  induction xs with
  | nil => simp
  | cons x xs ih =>
    cases x with
    | mk slot index =>
      rw [List.forIn_cons] at checked
      by_cases held : d.liveOnExit true slot = true
      · simp only [held, if_true, bind, Except.bind, pure, Except.pure] at checked
        exact List.forall_mem_cons.mpr ⟨held, ih checked⟩
      · simp [held, throw, bind, Except.bind] at checked

private theorem eligible (ok : d.hostSuccessResults objects = .ok xs) :
    xs = vacantParams d.args.zipIdx ∧ ∀ x ∈ xs, d.liveOnExit true x.1 = true := by
  simp only [Proc.hostSuccessResults, Proc.withHostExit_eq] at ok
  obtain ⟨out, slots, checked⟩ := Result.bind_ok ok
  obtain ⟨rfl, held⟩ := live _ _ _ checked
  exact ⟨vacant slots, held⟩

def source (l : Lane) := (l.formal, l.index)

theorem ofSlots_order (xs : List (Slot × Nat)) :
    (Publication.ofSlots symbol value xs).lanes.map source = xs := by
  simp only [Publication.ofSlots, List.map_map]
  change xs.zipIdx.map Prod.fst = _
  exact List.zipIdx_map_fst ..

/-- The entire declaration determines the read order, even when the
initially vacant result slots are interspersed with live inputs. -/
structure Declared (d : Proc) (p : Publication) : Prop where
  order : p.lanes.map source = vacantParams d.args.zipIdx
  success : ∀ l ∈ p.lanes, d.liveOnExit true l.formal = true

theorem Declared.slot (decl : Declared d p) (read : l ∈ p.lanes) :
    d.args[l.index]? = some l.formal ∧ l.formal.live = false ∧ d.liveOnExit true l.formal = true := by
  have selected : source l ∈ vacantParams d.args.zipIdx :=
    decl.order ▸ List.mem_map_of_mem read
  obtain ⟨indexed, fresh⟩ := List.mem_filter.mp selected
  exact ⟨by simpa [source] using List.mem_zipIdx_iff_getElem?.mp indexed,
    by simpa [source] using fresh, decl.success l read⟩

private theorem fromSlots (order : xs = vacantParams d.args.zipIdx)
    (held : ∀ x ∈ xs, d.liveOnExit true x.1 = true) :
    Declared d (Publication.ofSlots symbol value xs) :=
  ⟨(ofSlots_order _).trans order, fun l read => held (source l) (by
    have hit := List.mem_map_of_mem (f := source) read
    rwa [ofSlots_order] at hit)⟩

def frameStatus (m : Native.Module) (d : Proc) :=
  Publication.Status.of (m.faulty.contains d.name) (!(frameBinding m d).retire.isEmpty)

/-- The wrapper retires the persistent handles and auxiliary banks
    before publishing results. -/
structure Issued (w : Wrapper) (p : Publication) (m : Native.Module) (d : Proc)
    (protect : Bool) : Prop where
  suffix : ∃ init,
    let banked := m.frames.banked d.name
    let invoke := workerCall m d.name d.args.zipIdx (bankFrame banked d.args.length).2
    let dispose := if banked then m.frames.dispose d.name "rows" 0 d.args.length else []
    let state := frameBinding m d
    w.code = init ++ p.finish (frameStatus m d) invoke protect banked (state.retire ++ dispose) state.take

/-- The copied word-buffer entry uses a separate workspace convention. -/
def Ordinary (d : Proc) :=
  d.args.head?.any (fun s => s.live && s.ty == .owner) = false

theorem issued
    (built : exportWrapper m q symbol
      {protectCancellation := protect, embedded, byValue := value, workspace, invalidInputs := checks} = .ok w)
    (ordinary : Ordinary q.decl) :
    ∃ xs, q.decl.hostSuccessResults true = .ok xs ∧
      Declared q.decl (Publication.ofSlots symbol value xs) ∧
      Issued w (Publication.ofSlots symbol value xs) m q.decl protect := by
  unfold exportWrapper at built
  repeat' obtain ⟨_, _, built⟩ := Result.bind_ok built
  unfold Ordinary at ordinary
  simp only [ordinary, Bool.false_eq_true, if_false] at built
  cases workspace <;> simp only [Bool.false_eq_true, if_false, if_true, pure_bind] at built
  · obtain ⟨xs, pick, built⟩ := Result.bind_ok built
    obtain ⟨order, held⟩ := eligible pick
    refine ⟨xs, pick, fromSlots order held, ?_⟩
    obtain ⟨_, _, built⟩ := Result.bind_ok built
    cases built
    constructor
    simp only [List.length_zipIdx,show (Form.ordinary == .bound .dispatch) = false from rfl, Bool.and_false]
    exact ⟨_, rfl⟩
  · simp [throw, bind, Except.bind] at built

open Reference
open FrameOccupancy.Composition (Shaped layout Outputs Anchored Projection)

/-- A load of an uninitialized worker local has no value. Track the slot
and public destination with the loaded value, including the whole object
when one C parameter represents a product or array. -/
abbrev Loaded := Lane × Value

def read (slots : Slots) (lanes : List Lane) : Option (List Loaded) :=
  lanes.mapM fun l => do return (l, ← slots[l.index]?.join)

inductive ResultValue where
  | flag (ok : Bool)
  | zero (ty : String)
  | initialized (ty : String) (fields : List Loaded)

structure Effect where
  stores : List Loaded
  result : ResultValue

def observe (r : Publication.Reply) (slots : Slots) : Option Effect := do
  let stored ← read slots r.stores
  let result ← match r.result with
    | .flag ok => some (.flag ok)
    | .zero ty => some (.zero ty)
    | .initialized ty fields => ResultValue.initialized ty <$> read slots fields
  return ⟨stored, result⟩

def withheld (p : Publication) : Effect :=
  ⟨[], match p.resultType with | none => .flag false | some t => .zero t⟩

def delivered (p : Publication) (values : List Loaded) : Effect :=
  match p.resultType with
  | none => ⟨values, .flag true⟩
  | some ty => ⟨[], .initialized ty values⟩

/-- On failure the plan never loads a worker slot. It either returns false
without output stores or initializes every member of the public result to zero. -/
theorem refusal (p : Publication) (slots : Slots) :
    observe (p.reply false) slots = some (withheld p) := by
  cases p with
  | mk t ls => cases t <;> rfl

def Filled (rs : List Record) (slots : Slots) (v : Loaded) : Prop :=
  slots[v.1.index]? = some (some v.2) ∧ Shaped rs (layout rs v.1.formal.ty) v.2

private theorem loadAll (ls : List Lane) (init : ∀ l ∈ ls, ∃ v, Filled rs slots (l, v)) :
    ∃ values, read slots ls = some values ∧ values.map Prod.fst = ls ∧
      ∀ v ∈ values, Filled rs slots v := by
  induction ls with
  | nil => exact ⟨[], rfl, rfl, by simp⟩
  | cons l ls ih =>
    obtain ⟨⟨v, value, shaped⟩, more⟩ := List.forall_mem_cons.mp init
    obtain ⟨tail, ran, order, typed⟩ := ih more
    refine ⟨(l, v)::tail, ?_, by simp [order], List.forall_mem_cons.mpr ⟨⟨value,shaped⟩,typed⟩⟩
    unfold read at ran ⊢
    rw [List.mapM_cons,ran]
    simp [value]

/-- The public outputs consist exactly of the values in the initially
vacant formal slots, in declaration order. Each load has its declared shape. -/
theorem Declared.publish (h : Declared d p) (done : Outputs rs d args true slots) :
    ∃ values, observe (p.reply true) slots = some (delivered p values) ∧
      values.map Prod.fst = p.lanes ∧ ∀ v ∈ values, Filled rs slots v := by
  have init : ∀ l ∈ p.lanes, ∃ v, Filled rs slots (l,v) := by
    intro l hit
    obtain ⟨atSlot,_,live⟩ := h.slot hit
    obtain ⟨v,value,shape⟩ := done.stored atSlot live
    refine ⟨v, ?_, shape⟩
    rw [CallInventory.value_eq_join] at value
    cases get : slots[l.index]? <;> simp [get] at value
    exact congrArg some value
  obtain ⟨values,loaded,align,each⟩ := loadAll p.lanes init
  refine ⟨values, ?_, align, each⟩
  cases mode : p.resultType <;> simp [observe,Publication.reply,delivered,mode,loaded,show read slots [] = some [] from rfl]

/-- A successful reference result with a named lender carries a projection
    of the incoming argument in the corresponding host result lane. -/
theorem Declared.loan (decl : Declared d p) (done : Outputs rs d args true slots)
    (lane : l ∈ p.lanes) (ref_ : l.formal.ty = .ref ty) (named : l.formal.exactRoot? = some name)
    (index : Check.slotIndex d name = .ok j) (input : Anchored d args j) :
    ∃ values root target, observe (p.reply true) slots = some (delivered p values) ∧
      (l, .reference target) ∈ values ∧ args[j]?.join = some root ∧ Projection root (.reference target) := by
  obtain ⟨pos,_,retained⟩ := decl.slot lane
  obtain ⟨root,v,source_,value,path⟩ := done.returned.origin _ _ _ _ _ pos ref_ named index retained input
  obtain ⟨values,reply,order,typed⟩ := decl.publish done
  rw [←order] at lane
  obtain ⟨⟨_,x⟩,seen,rfl⟩ := List.mem_map.mp lane
  rw [(typed _ seen).1] at value
  cases Option.some.inj value
  exact ⟨values,root,v,reply,seen,source_,path⟩

/-- An opaque result passes the address of the descriptor's value field.
    The domain identifies the disposer through a static pointer or the import table. -/
theorem Declared.opaque_loan (decl : Declared d p) (status : p.resultType = none)
    (lane : l ∈ p.lanes) (ref_ : l.formal.ty = .ref t)
    (private_ : Snapshot.type? host l.formal = some t) :
    let i := l.index
    let localName := s!"domain{i}"
    let setup := if (host.importedDrop? t).isSome then
        [s!"  {Snapshot.reader t} x{i}; x{i}.domain = &{host.dropName t};"]
      else
        [s!"  static void (*const {localName})({host.ctype t} *) = {host.dropName t};",
         s!"  {Snapshot.reader t} x{i}; x{i}.domain = &{localName};"]
    Snapshot.localArg host owned l.formal i = setup ∧
    Snapshot.argument i l.formal byValue = s!"&x{i}.value" ∧
    s!"  *{l.name} = x{i};" ∈ p.writes := by
  have fresh := (decl.slot lane).2.1
  refine ⟨?_,by simp [Snapshot.argument,fresh],?_⟩
  · simp only [Snapshot.localArg,private_,ref_,fresh,↓reduceIte,Bool.false_eq_true]
    unfold Snapshot.readOutput Snapshot.readerDomain Native.Layout.dropName
    cases host.importedDrop? t <;> rfl
  simp only [Publication.writes,Publication.reply,status,if_true]
  exact List.mem_map.mpr ⟨l,lane,rfl⟩

/-- A method returning this carrier needs the final link's disposer.
    Its type belongs to the owner set used for worker placement. -/
theorem method_loan (method : d.nativeLeaf = some (.indirect member)) (arg : s ∈ d.args)
    (ref_ : s.ty = .ref t) (result_ : s.methodMode = .output)
    (opaque_ : Foreign.privateCarrier? rs (.ref t, .output) = some t) :
    Native.foreignArguments (Foreign.tableParam rs (s.ty,s.methodMode)) (records := rs) =
      ["struct " ++ Snapshot.reader t ++ " *"] ∧ t ∈ Foreign.hostOwners rs d := by
  constructor
  · rw [ref_,result_]
    change Native.foreignArguments (.objectOut (.ref t)) (records := rs) = _
    simp [Native.foreignArguments,Native.foreignObjectType,opaque_]
  · simp only [Foreign.hostOwners,method,↓reduceIte,Packages.mem_eraseDups]
    refine List.mem_filterMap.mpr ⟨s,arg,?_⟩
    rw [ref_,result_]
    change (Foreign.receiverStore? (.ref t,.output) <|> Foreign.privateCarrier? rs (.ref t,.output)) = some t
    simp only [Foreign.receiverStore?,opaque_]
    split <;> rfl

abbrev Outcome := Option (Bool × Slots)

variable {result : Outcome}

/-- A worker reports 1 and 0 on ordinary exits. Faults use the integer
status convention and a negative code. -/
def Reports (faulty : Bool) (code : Int) : Outcome → Prop
  | none => faulty = true ∧ code < 0
  | some (ok, _) => code = if ok then 1 else 0

/-- Saving a worker status for fault cleanup preserves the success test. -/
def allows : Publication.Status → Int → Bool
  | .flag, code => code != 0
  | .code, code | .store, code => code == 1

theorem Reports.allows (h : Reports faulty code result) :
    allows (.of faulty persistent) code = result.any Prod.fst := by
  cases result with
  | none =>
    obtain ⟨rfl, neg⟩ := h
    cases persistent <;> simp [allows, Publication.Status.of, show code ≠ 1 by omega]
  | some r =>
    rcases r with ⟨ok,s⟩
    cases ok <;> cases faulty <;> cases persistent <;> cases h <;> rfl

/-- Only executing wrappers take ownership. Their ordered inputs determine
    which disposers they clear. Each restore uses the matching saved pointer. -/
theorem owner_plan (m : Native.Module) (d : Proc) (part : BoundPart) :
    let state := frameBinding m d part
    ∃ xs : List (Slot × Nat), xs.Sublist d.args.zipIdx ∧
      (∀ s i, (s,i) ∈ xs ↔ part ≠ .dispatch ∧ d.args[i]? = some s ∧ Snapshot.take m.layout s) ∧
      state.take = xs.map (fun (_,i) => s!"  x{i}->drop = NULL;") ∧
      let saved := xs.filterMap fun (s,i) =>
        (Snapshot.restore d s (m.faulty.contains d.name)).map fun test => (s.ty,i,test)
      ∃ init other,
        state.prepare = init ++ saved.map (fun (t,i,_) => s!"  void (*drop{i})({m.layout.ctype t} *) = x{i}->drop;") ∧
        state.retire = other ++ saved.map (fun (_,i,test) => s!"  if ({test}) x{i}->drop = drop{i};") := by
  let xs := if part == .dispatch then [] else d.args.zipIdx.filter fun (s,_) => Snapshot.take m.layout s
  refine ⟨xs,?_,?_,rfl,_,_,rfl,rfl⟩
  · unfold xs; split <;> first | exact List.nil_sublist _ | exact List.filter_sublist
  · intro s i
    cases part <;> simp +decide [xs,List.mem_zipIdx_iff_getElem?]

/-- Interpret the conditions used to reinstall a moved owner's disposer. -/
def restoresOwner (code : Int) (ok : Bool) : Option String → Option Bool
  | none => some false
  | some "true" => some true
  | some "ok" => some ok
  | some "!ok" => some (!ok)
  | some "state_status == 0" => some (decide (code = 0))
  | some "state_status >= 0" => some (decide (code ≥ 0))
  | _ => none

/-- After an admitted worker call, an input's disposer is restored exactly
    when that slot is occupied. No input is published as a fresh result. -/
theorem owner_exit (done : Execution.Exit rs d args before result after)
    (reported : Reports faulty code result) (slot : d.args[i]? = some s)
    (moved : Snapshot.take host s) (decl : Declared d p) :
    restoresOwner code (allows (.of faulty persistent) code) (Snapshot.restore d s faulty) =
      some (result.any fun r => r.2[i]?.join.isSome) ∧ ∀ l ∈ p.lanes, l.index ≠ i := by
  constructor
  · rw [reported.allows]
    cases result with
    | none =>
      obtain ⟨rfl,neg⟩ := reported
      cases yes : d.liveOnExit true s <;> cases no : d.liveOnExit false s <;>
        simp [Snapshot.restore,restoresOwner,yes,no,show code ≠ 0 by omega,show ¬code ≥ 0 by omega]
    | some row =>
      obtain ⟨ok,slots⟩ := row
      simp only [Option.any_some,(done.outputs _ _ rfl).returned.present i _ slot]
      cases ok <;> cases faulty <;> cases reported <;>
        cases yes : d.liveOnExit true s <;> cases no : d.liveOnExit false s <;>
        simp [Snapshot.restore,restoresOwner,yes,no]
  · intro l hit same
    obtain ⟨pos,fresh,_⟩ := decl.slot hit
    rw [same,slot] at pos
    cases Option.some.inj pos
    simp [Snapshot.take,Snapshot.hasValueInput,fresh] at moved

/-- The wrapper saves the incoming pointer when it has a restore branch.
    A live return recovers that exact pointer, including across worker units. -/
theorem owner_disposer {i : Nat} (done : Execution.Exit rs d args before result after)
    (reported : Reports faulty code result) (slot : d.args[i]? = some s)
    (moved : Snapshot.take host s) (decl : Declared d p) (ptr : α) :
    let test := Snapshot.restore d s faulty
    let saved := test.map fun _ => ptr
    (restoresOwner code (allows (.of faulty persistent) code) test).map (fun keep => if keep then saved else none) =
      some (if result.any (fun r => r.2[i]?.join.isSome) then some ptr else none) := by
  dsimp only
  have mask := (owner_exit (persistent := persistent) done reported slot moved decl).1
  rw [mask]
  cases h : Snapshot.restore d s faulty with
  | some _ => rfl
  | none =>
    rw [h] at mask
    rw [←Option.some.inj mask]
    rfl

def Published (p : Publication) (rs : List Record) (ok : Bool) : Outcome → Prop
  | some (true,slots) => ∃ values, observe (p.reply ok) slots = some (delivered p values) ∧
      values.map Prod.fst = p.lanes ∧ ∀ v ∈ values, Filled rs slots v
  | _ => ∀ slots, observe (p.reply ok) slots = some (withheld p)

/-- The final code uses a plan with the required publication semantics,
when the worker reports the certified Reference outcome. Refusal and fault
are independent of the contents of every result local. -/
theorem issued_exit
    (built : exportWrapper m q symbol
      {protectCancellation := protect, embedded, byValue := value, workspace, invalidInputs := checks} = .ok w)
    (ordinary : Ordinary q.decl)
    (done : Execution.Exit rs q.decl args before result after)
    (reported : Reports (m.faulty.contains q.decl.name) code result) :
    ∃ plan, Issued w plan m q.decl protect ∧ Declared q.decl plan ∧
      Published plan rs (allows (frameStatus m q.decl) code) result := by
  obtain ⟨xs, _, decl, tail⟩ := issued built ordinary
  refine ⟨_, tail, decl, ?_⟩
  rw [frameStatus,reported.allows]
  cases result with
  | none => exact refusal _
  | some r =>
    rcases r with ⟨ok, slots⟩
    cases ok
    · exact refusal _
    · exact decl.publish (done.outputs true slots rfl)

private theorem preparation
    (prepared : Native.prepareCallable graph name symbol embedded value policy options workspace none binding = .ok run)
    (found : Native.lookupProc graph name = .ok proc) (ordinary : Ordinary proc.decl) :
    ∃ protect, exportWrapper run.lowering.toModule proc symbol
      {protectCancellation := protect, embedded, byValue := value, workspace} = .ok run.wrapper := by
  unfold Native.prepareCallable at prepared
  obtain ⟨_, hit, prepared⟩ := Result.bind_ok prepared
  cases Except.ok.inj (hit.symm.trans found)
  obtain ⟨_, _, prepared⟩ := Result.bind_ok prepared
  obtain ⟨_, _, prepared⟩ := Result.bind_ok prepared
  unfold Ordinary at ordinary
  simp only [Option.isNone_none, ordinary, Bool.true_and, Bool.false_eq_true, if_false, pure_bind] at prepared
  obtain ⟨_, _, prepared⟩ := Result.bind_ok prepared
  obtain ⟨_, _, prepared⟩ := Result.bind_ok prepared
  obtain ⟨_, _, prepared⟩ := Result.bind_ok prepared
  obtain ⟨_, wrapped, prepared⟩ := Result.bind_ok prepared
  cases prepared
  exact ⟨_, wrapped⟩

/-- The wrapper prepared for a named C export calls the selected worker.
Its emitted tail publishes exactly the initial vacancies on a successful
worker return and withholds them on a refusal or fault. -/
theorem callable_exit
    (prepared : Native.prepareCallable graph name symbol embedded value policy options workspace none binding = .ok run)
    (found : Native.lookupProc graph name = .ok proc) (ordinary : Ordinary proc.decl)
    (done : Execution.Exit graph.records proc.decl args before result after)
    (reported : Reports (run.lowering.toModule.faulty.contains proc.decl.name) code result) :
    ∃ protect plan, let m := run.lowering.toModule
      Issued run.wrapper plan m proc.decl protect ∧ Declared proc.decl plan ∧
        Published plan graph.records (allows (frameStatus m proc.decl) code) result := by
  obtain ⟨protect, built⟩ := preparation prepared found ordinary
  exact ⟨protect, issued_exit built ordinary done reported⟩

end ViveProofs.ABI
