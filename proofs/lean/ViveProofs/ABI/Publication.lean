-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native
import Vive.Core.Requirements.Permissions
import ViveProofs.ABI.Carriers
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

private theorem named_mem (names : List String) (fields : List (Slot × Nat))
    (h : r ∈ names.filterMap (Vive.Analysis.NameIndex.first (fun (s,_) => s.name) fields).get) :
    r ∈ fields ∧ names.contains r.1.name := by
  obtain ⟨name,hname,found⟩ := List.mem_filterMap.mp h
  have eq := List.find?_some found
  change (r.1.name == name) = true at eq
  rw [beq_iff_eq.mp eq]
  exact ⟨List.mem_of_find?_eq_some found,by simpa using hname⟩

private def edge (o : HostResults) (ok : Bool) := if ok then o.yes else o.no

theorem payload (d : Proc) (byValue : Ty → Bool) (ok : Bool)
    (h : r ∈ edge (d.hostResults (vacantParams d.args.zipIdx) byValue) ok) :
    d.args[r.2]? = some r.1 ∧ (!r.1.live || ((d.takenInputs?.getD []).contains r.1.name && byValue r.1.ty)) ∧
      d.liveOnExit ok r.1 := by
  let taken := d.takenInputs?.getD []
  let candidates := if taken.isEmpty then vacantParams d.args.zipIdx else
    d.args.zipIdx.filter fun (s,_) => !s.live || (taken.contains s.name && byValue s.ty)
  let fields := candidates.filter fun (s,_) => d.yes.contains s.name || d.no.contains s.name
  let named := Vive.Analysis.NameIndex.first (fun (s,_) => s.name) fields
  change r ∈ edge (if d.takenInputs?.isSome && !fields.tail.isEmpty then
      ⟨fields,d.yes.filterMap named.get,d.no.filterMap named.get⟩
    else ⟨fields,fields.filter (d.yes.contains ·.1.name),fields.filter (d.no.contains ·.1.name)⟩) ok at h
  have chosen : r ∈ fields ∧ d.liveOnExit ok r.1 := by
    split at h
    · cases ok <;> apply named_mem _ fields h
    · cases ok <;> exact List.mem_filter.mp h
  have hyp := (List.mem_filter.mp chosen.1).1
  have eligible : r ∈ d.args.zipIdx ∧ (!r.1.live || (taken.contains r.1.name && byValue r.1.ty)) := by
    unfold candidates at hyp
    split at hyp
    · obtain ⟨param,vacant⟩ := List.mem_filter.mp hyp
      exact ⟨param, by simp [vacant]⟩
    · exact List.mem_filter.mp hyp
  exact ⟨by simpa using List.mem_zipIdx_iff_getElem?.mp eligible.1, eligible.2, chosen.2⟩

def source (l : Lane) := (l.formal, l.index)

def selected (p : Publication) (ok : Bool) := if ok then p.lanes else p.errors

theorem ofSlots_order (roles : HostResults) (ok : Bool) :
    let p := Publication.ofSlots symbol value roles label
    (selected p ok).map source = if ok || p.resultType.isSome then edge roles ok else [] := by
  cases ok
  · cases value
    · rfl
    · cases empty : roles.no.isEmpty
      · simp only [selected,edge,Publication.ofSlots,empty,Bool.not_false,Bool.true_and,
          Bool.false_eq_true,Option.isSome_some,Bool.false_or,↓reduceIte,List.map_map]
        change roles.no.zipIdx.map Prod.fst = _
        exact List.zipIdx_map_fst ..
      · simp [selected,edge,Publication.ofSlots,List.isEmpty_iff.mp empty]
  · simp only [selected,edge,Publication.ofSlots,Bool.true_or,↓reduceIte,List.map_map]
    change roles.yes.zipIdx.map Prod.fst = _
    exact List.zipIdx_map_fst ..

structure Declared (d : Proc) (host : Native.Layout) (p : Publication) : Prop where
  order : ∀ ok, (selected p ok).map source =
    if ok || p.resultType.isSome then edge (d.hostResults (vacantParams d.args.zipIdx) host.isPublicObject) ok else []

theorem Declared.slot (decl : Declared d host p) (ok : Bool) (read : l ∈ selected p ok) :
    d.args[l.index]? = some l.formal ∧
      (!l.formal.live || ((d.takenInputs?.getD []).contains l.formal.name && host.isPublicObject l.formal.ty)) ∧
      d.liveOnExit ok l.formal := by
  have chosen := List.mem_map_of_mem (f := source) read
  rw [decl.order] at chosen
  split at chosen
  · exact payload d host.isPublicObject ok (r := source l) chosen
  · contradiction

def frameStatus (m : Native.Module) (d : Proc) :=
  Publication.Status.of (m.faulty.contains d.name) (!(frameBinding m d).retire.isEmpty)

/-- The wrapper retires the persistent handles and auxiliary banks
    before publishing results. -/
structure Issued (w : Wrapper) (p : Publication) (m : Native.Module) (d : Proc)
    (protect : Bool) : Prop where
  suffix : ∃ init,
    let banked := m.frames.banked d.name
    let invoke := workerCall m d d.args.zipIdx (bankFrame banked d.args.length).2
    let dispose := if banked then m.frames.dispose d.name "rows" 0 d.args.length else []
    let state := frameBinding m d
    w.code = init ++ p.finish (frameStatus m d) invoke protect banked (state.retire ++ dispose) state.take

/-- The copied word-buffer entry uses a separate workspace convention. -/
def Ordinary (d : Proc) :=
  d.args.head?.any (fun s => s.live && s.ty == .owner) = false

theorem issued
    (built : exportWrapper m q symbol
      {protectCancellation := protect, embedded, byValue := value, workspace} = .ok w)
    (ordinary : Ordinary q.decl) :
    ∃ xs, q.decl.hostEntryResults (objects := true) = .ok xs ∧
      let plan := Publication.ofSlots symbol value (q.decl.hostResults xs m.layout.isPublicObject) q.decl.hostLabel
      Declared q.decl m.layout plan ∧ Issued w plan m q.decl protect := by
  unfold exportWrapper at built
  repeat' obtain ⟨_, _, built⟩ := Result.bind_ok built
  unfold Ordinary at ordinary
  simp only [ordinary, Bool.false_eq_true, if_false] at built
  cases workspace <;> simp only [Bool.false_eq_true, if_false, if_true, pure_bind] at built
  · obtain ⟨xs, pick, built⟩ := Result.bind_ok built
    refine ⟨xs, pick, ⟨by rw [vacant pick]; exact ofSlots_order _⟩, ?_⟩
    obtain ⟨_, prepared, built⟩ := Result.bind_ok built
    rw [frameBinding_prepared m _ prepared] at built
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
  | initialized (ty : String) (ok : Bool) (fields : List Loaded)

structure Effect where
  stores : List Loaded
  result : ResultValue

def observe (r : Publication.Reply) (slots : Slots) : Option Effect := do
  let stored ← read slots r.stores
  let result ← match r.result with
    | .flag ok => some (.flag ok)
    | .zero ty => some (.zero ty)
    | .initialized ty ok fields => ResultValue.initialized ty ok <$> read slots fields
  return ⟨stored, result⟩

def withheld (p : Publication) : Effect :=
  ⟨[], match p.resultType with | none => .flag false | some t => .zero t⟩

def delivered (p : Publication) (ok : Bool) (values : List Loaded) : Effect :=
  match p.resultType with
  | none => ⟨if ok then values else [], .flag ok⟩
  | some ty => ⟨[], if ok || !p.errors.isEmpty then .initialized ty ok values else .zero ty⟩

/-- Preflight failure and worker faults never read a result. -/
theorem aborted (p : Publication) (slots : Slots) :
    observe p.abort slots = some (withheld p) := by
  cases p with | mk t _ _ => cases t <;> rfl

/-- The status ABI leaves result pointers untouched on refusal. -/
theorem refusal (p : Publication) (status : p.resultType = none) (slots : Slots) :
    observe (p.reply false) slots = some (withheld p) := by
  simp [Publication.reply,status,withheld,observe,read]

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

/-- Each selected host result loads a live slot of its declared shape. -/
theorem Declared.publish (h : Declared d host p) (done : Outputs rs d args ok slots) :
    ∃ values, observe (p.reply ok) slots = some (delivered p ok values) ∧
      values.map Prod.fst = selected p ok ∧ ∀ v ∈ values, Filled rs slots v := by
  have init : ∀ l ∈ selected p ok, ∃ v, Filled rs slots (l,v) := by
    intro l hit
    obtain ⟨atSlot,_,live⟩ := h.slot ok hit
    obtain ⟨v,value,shape⟩ := done.stored atSlot live
    refine ⟨v, ?_, shape⟩
    rw [CallInventory.value_eq_join] at value
    cases get : slots[l.index]? <;> simp [get] at value
    exact congrArg some value
  obtain ⟨values,loaded,align,each⟩ := loadAll _ init
  refine ⟨values, ?_, align, each⟩
  cases ok <;> simp only [selected,Bool.false_eq_true,↓reduceIte] at loaded
  all_goals cases mode : p.resultType <;> cases err : p.errors.isEmpty <;>
    simp [observe,Publication.reply,delivered,mode,err,loaded,show read slots [] = some [] from rfl]

/-- A successful reference result with a named lender carries a projection
    of the incoming argument in the corresponding host result lane. -/
theorem Declared.loan (decl : Declared d host p) (done : Outputs rs d args true slots)
    (lane : l ∈ p.lanes) (ref_ : l.formal.ty = .ref ty) (named : l.formal.exactRoot? = some name)
    (index : Check.slotIndex d name = .ok j) (input : Anchored d args j) :
    ∃ values root target, observe (p.reply true) slots = some (delivered p true values) ∧
      (l, .reference target) ∈ values ∧ args[j]?.join = some root ∧ Projection root (.reference target) := by
  obtain ⟨pos,_,retained⟩ := decl.slot true lane
  obtain ⟨root,v,source_,value,path⟩ := done.returned.origin _ _ _ _ _ pos ref_ named index retained input
  obtain ⟨values,reply,order,typed⟩ := decl.publish done
  change values.map Prod.fst = p.lanes at order
  rw [←order] at lane
  obtain ⟨⟨_,x⟩,seen,rfl⟩ := List.mem_map.mp lane
  rw [(typed _ seen).1] at value
  cases Option.some.inj value
  exact ⟨values,root,v,reply,seen,source_,path⟩

/-- An opaque result passes the address of the descriptor's value field.
    The domain identifies the disposer through a static pointer or the import table. -/
theorem Declared.opaque_loan (decl : Declared d host p) (status : p.resultType = none)
    (lane : l ∈ p.lanes) (ref_ : l.formal.ty = .ref t)
    (private_ : Snapshot.type? host l.formal = some t) :
    let i := l.index
    let localName := s!"domain{i}"
    let setup := if (host.importedDrop? t).isSome then
        [s!"  {Snapshot.reader t} x{i}; x{i}.domain = &{host.dropName t};"]
      else
        [s!"  static void (*const {localName})({host.ctype t} *) = {host.dropName t};",
         s!"  {Snapshot.reader t} x{i}; x{i}.domain = &{localName};"]
    Snapshot.localArg host owned d l.formal i = setup ∧
    Snapshot.argument d i l.formal byValue = s!"&x{i}.value" ∧
    s!"  *{l.name} = x{i};" ∈ p.writes := by
  have fresh : l.formal.live = false := by
    simpa [ref_,Native.Layout.isPublicObject,Ty.isScalar] using (decl.slot true lane).2.1
  refine ⟨?_,by simp [Snapshot.argument,fresh],?_⟩
  · simp only [Snapshot.localArg,private_,ref_,fresh,↓reduceIte,Bool.false_eq_true]
    unfold Snapshot.readOutput Snapshot.readerDomain Native.Layout.dropName
    cases host.importedDrop? t <;> rfl
  simp only [Publication.writes,Publication.reply,status,if_true]
  exact List.mem_map.mpr ⟨l,lane,rfl⟩

/-- A method returning this carrier needs the final link's disposer.
    Its type belongs to the owner set used for worker placement. -/
theorem method_loan {index : RecordIndex rs} (method : d.nativeLeaf = some (.indirect member)) (arg : s ∈ d.args)
    (ref_ : s.ty = .ref t) (result_ : s.methodMode = .output)
    (opaque_ : Foreign.privateCarrier? index.val (.ref t, .output) = some t) :
    Native.foreignArguments (Foreign.tableParam index.val (s.ty,s.methodMode)) (find := index.val) =
      ["struct " ++ Snapshot.reader t ++ " *"] ∧ t ∈ Foreign.hostOwners rs d := by
  constructor
  · rw [ref_,result_]
    change Native.foreignArguments (.objectOut (.ref t)) (find := index.val) = _
    simp [Native.foreignArguments,Native.foreignObjectType,opaque_]
  · simp only [Foreign.hostOwners,method,↓reduceIte,Packages.mem_eraseDups]
    refine List.mem_filterMap.mpr ⟨s,arg,?_⟩
    rw [ref_,result_]
    rw [index.lookup_eq] at opaque_
    change (Foreign.receiverStore? (.ref t,.output) <|> Foreign.privateCarrier? (findDecl? rs Record.name) (.ref t,.output)) = some t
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
      (∀ s i, (s,i) ∈ xs ↔ part ≠ .dispatch ∧ d.args[i]? = some s ∧ Snapshot.take m.layout d s i) ∧
      let (snapshots,owners) := xs.partition (Foreign.admitsSnapshot m.graph.records ·.1.ty)
      state.take = snapshots.map (fun (_,i) => s!"  x{i}->ready = 0;") ++ owners.map (fun (_,i) => s!"  x{i}->drop = NULL;") ∧
      let returning := fun (args : List (Slot × Nat)) => args.filterMap fun (s,i) =>
        (Snapshot.restore d s (m.faulty.contains d.name)).map fun test => (s.ty,i,test)
      let saved := returning owners
      ∃ init other,
        state.prepare = init ++ saved.map (fun (t,i,_) => s!"  void (*drop{i})({m.layout.ctype t} *) = x{i}->drop;") ∧
        state.retire = (other ++ (returning snapshots).map (fun (_,i,test) => s!"  if ({test}) x{i}->ready = 1;")) ++
          saved.map (fun (_,i,test) => s!"  if ({test}) x{i}->drop = drop{i};") := by
  let xs := if part == .dispatch then [] else d.args.zipIdx.filter fun (s,i) => Snapshot.take m.layout d s i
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

/-- After an admitted worker call, an owner's disposer is restored exactly
    when that slot is occupied. The owner cannot also be a result lane. -/
theorem owner_exit (done : Execution.Exit rs d args before result after)
    (reported : Reports faulty code result) (slot : d.args[i]? = some s)
    (moved : Snapshot.take host d s i) (decl : Declared d host p) :
    restoresOwner code (allows (.of faulty persistent) code) (Snapshot.restore d s faulty) =
      some (result.any fun r => r.2[i]?.join.isSome) ∧ ∀ ok l, l ∈ selected p ok → l.index ≠ i := by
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
  · intro ok l hit same
    obtain ⟨pos,fresh,_⟩ := decl.slot ok hit
    rw [same,slot] at pos
    cases Option.some.inj pos
    simp [Snapshot.take,Snapshot.privateInput,Snapshot.hasValueInput] at moved
    simp [moved.1.1.1.1,moved.1.2] at fresh

/-- The wrapper saves the incoming pointer when it has a restore branch.
    A live return recovers that exact pointer, including across worker units. -/
theorem owner_disposer {i : Nat} (done : Execution.Exit rs d args before result after)
    (reported : Reports faulty code result) (slot : d.args[i]? = some s)
    (moved : Snapshot.take host d s i) (decl : Declared d host p) (ptr : α) :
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

def workerReply (p : Publication) (test : Publication.Status) (code : Int) :=
  if allows test code then p.reply true else if code == 0 then p.reply false else p.abort

theorem Reports.reply (h : Reports faulty code result) :
    workerReply p (.of faulty persistent) code = result.elim p.abort (fun r => p.reply r.1) := by
  rw [workerReply,h.allows]
  cases result with
  | none => simp [show code ≠ 0 by have := h.2; omega]
  | some row =>
    rcases row with ⟨ok,slots⟩
    cases ok <;> cases h <;> rfl

def Published (p : Publication) (rs : List Record) (r : Publication.Reply) : Outcome → Prop
  | some (ok,slots) => ∃ values, observe r slots = some (delivered p ok values) ∧
      values.map Prod.fst = selected p ok ∧ ∀ v ∈ values, Filled rs slots v
  | none => ∀ slots, observe r slots = some (withheld p)

/-- The final plan reads only declared live results of the reported
ordinary exit. A fault is independent of every worker result. -/
theorem issued_exit
    (built : exportWrapper m q symbol
      {protectCancellation := protect, embedded, byValue := value, workspace} = .ok w)
    (ordinary : Ordinary q.decl)
    (done : Execution.Exit rs q.decl args before result after)
    (reported : Reports (m.faulty.contains q.decl.name) code result) :
    ∃ plan, Issued w plan m q.decl protect ∧ Declared q.decl m.layout plan ∧
      Published plan rs (workerReply plan (frameStatus m q.decl) code) result := by
  obtain ⟨xs, _, decl, tail⟩ := issued built ordinary
  refine ⟨_, tail, decl, ?_⟩
  rw [frameStatus,reported.reply]
  cases result with
  | none => exact aborted _
  | some r =>
    rcases r with ⟨ok, slots⟩
    exact decl.publish (done.outputs ok slots rfl)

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

/-- The C export prepared for a named worker publishes only the
selected payload. Status pointers receive results only on success. -/
theorem callable_exit
    (prepared : Native.prepareCallable graph name symbol embedded value policy options workspace none binding = .ok run)
    (found : Native.lookupProc graph name = .ok proc) (ordinary : Ordinary proc.decl)
    (done : Execution.Exit graph.records proc.decl args before result after)
    (reported : Reports (run.lowering.toModule.faulty.contains proc.decl.name) code result) :
    ∃ protect plan, let m := run.lowering.toModule
      Issued run.wrapper plan m proc.decl protect ∧ Declared proc.decl m.layout plan ∧
        Published plan graph.records (workerReply plan (frameStatus m proc.decl) code) result := by
  obtain ⟨protect, built⟩ := preparation prepared found ordinary
  exact ⟨protect, issued_exit built ordinary done reported⟩

end ViveProofs.ABI
