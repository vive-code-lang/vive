-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.Declared
import Vive.Core.Check.Contract
import Vive.Core.Check.Provenance
import ViveProofs.Packages.Grants

/-! A region grant trusts the declaring module to maintain a live, initialized
    allocation. The checker fixes the owner, field indexes and loan root. -/
namespace ViveProofs.Packages.Grants.Region
open Vive.Core

def WordField (r : Record) (i : Nat) (name : String) : Prop :=
  ∃ h : i < r.fields.length, r.fields[i].name = name ∧ r.fields[i].ty = .word

structure Allocation (d : Proc) (r : Record) (address extent : String) (i j : Nat) : Prop where
  owner : ∃ types, d.args.head!.ty.referent = .named r.name types
  origin : r.origin = d.origin
  unshared : r.peer = none
  hidden : r.isPrivate
  noCopy : r.derives.contains .duplicate = false
  ordinary : r.anchor = none ∧ r.pairedFields = none ∧ r.cases = []
  start : WordField r i address
  count : if extent = "1" then i = j else WordField r j extent ∧ i ≠ j

private theorem field (ok : r.fields.findIdx? (fun f => f.name == name && f.ty == .word) = some i) :
    WordField r i name := by
  obtain ⟨bound,pred,_⟩ := List.findIdx?_eq_some_iff_getElem.mp ok
  exact ⟨bound,by simpa using pred⟩

theorem allocation (ok : Foreign.regionFields d records address extent = .ok (i,j)) :
    ∃ r ∈ records, Allocation d r address extent i j := by
  unfold Foreign.regionFields at ok
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  rename_i name types ty _ r found
  simp only [pure_bind] at ok
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  rename_i guard ne
  have named : r.name = name := by simpa using List.find?_some found
  simp only [Bool.and_eq_true,beq_iff_eq,Bool.not_eq_true',and_assoc] at guard
  obtain ⟨hidden,origin,peer,dup,properties⟩ := guard
  refine ⟨r,List.mem_of_find?_eq_some found,⟨types,by rw [named,ty]⟩,origin,by simpa using peer,hidden,dup,by simpa using properties,?_,?_⟩
  all_goals repeat' first | contradiction | split at ok
  all_goals obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Except.ok.inj ok)
  · exact field (by assumption)
  · exact field (by assumption)
  · simp_all
  · rename_i _ a ha one _ b hb
    rw [if_neg (fun eq => one (beq_iff_eq.mpr eq))]
    refine ⟨field hb, ?_⟩
    rintro rfl
    obtain ⟨_,first,_⟩ := field ha
    obtain ⟨_,second,_⟩ := field hb
    exact ne (beq_iff_eq.mpr (first.symm.trans second))

theorem Allocation.open_origin (a : Allocation d r address extent i j) (open_ : r.canOpenFrom o) :
    o = some d.origin := by
  simp [Record.canOpenFrom,a.hidden,a.origin] at open_
  exact open_.2

theorem Allocation.open_site {site : LayoutSite} (a : Allocation d r address extent i j) (opened : r.canOpenAt site) :
    site.file = d.origin := by
  simpa [Record.layoutAuthority,LayoutSite.grants,a.unshared] using a.open_origin opened

inductive Loan (records : List Record) : Ty → MethodMode → Ty → Prop where
  | edit : Loan records (.named n ts) .edit .mutbytes
  | typed (layout : ∃ shape, ObjectShape.ofType records elem = .ok shape ∧ shape.plain) :
      Loan records (.named n ts) .edit (.view true elem)
  | single : Loan records (.ref t) .input (.ref elem)
  | shared (layout : elem = .bytes ∨ ∃ shape, ObjectShape.ofType records elem = .ok shape ∧ shape.plain) :
      Loan records (.ref t) .input (.slice elem)

private theorem profile (ok : Foreign.regionLoan records owner view) :
    Loan records owner.ty owner.methodMode view.ty := by
  unfold Foreign.regionLoan at ok
  split at ok
  · rename_i ty mode result
    rw [ty,mode,result]
    exact .edit
  · rename_i elem ty mode result
    rw [ty,mode,result]
    exact .typed (ObjectShape.plainElement_iff.mp ok)
  · rename_i elem ty mode result
    rw [ty,mode,result]
    exact .single
  · rename_i elem ty mode result
    rw [ty,mode,result]
    apply Loan.shared
    rcases Bool.or_eq_true_iff.mp ok with bytes | layout
    · exact .inl (eq_of_beq bytes)
    · exact .inr (ObjectShape.plainElement_iff.mp layout)
  · contradiction

structure Frame (records : List Record) (d : Proc) (owner view : Slot) : Prop where
  args : d.args = [owner,view]
  mode : d.foreignMode = .noescape
  direct : d.cCall? = none
  profile : Loan records owner.ty owner.methodMode view.ty
  retained : owner.live ∧ d.liveOnExit true owner ∧ d.liveOnExit false owner
  fresh : view.live = false ∧ d.liveOnExit true view ∧ d.liveOnExit false view = false
  root : view.exactRoot? = some owner.name

def Contract (records : List Record) (d : Proc) (r : Record) (address extent : String) : Prop :=
  ∃ owner view i j, Frame records (Admission.contract d) owner view ∧
    Allocation (Admission.contract d) r address extent i j ∧ Foreign.oneObject view.ty = (extent == "1")

theorem admitted (ok : Foreign.checkRegion d records address extent = .ok ()) :
    d.callback = none ∧ ∃ r ∈ records, Contract records d r address extent := by
  unfold Foreign.checkRegion at ok
  split at ok <;> try contradiction
  rename_i owner view args
  dsimp only at ok
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  rename_i single h
  simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,and_assoc,Option.isNone_iff_eq_none] at h
  obtain ⟨cb,abi,noEscape,loan,yes,no,fresh,root⟩ := h
  have permitted := profile loan
  have live : owner.live := by
    cases l : owner.live
    · simp [Slot.methodMode,l] at permitted
      generalize owner.ty = a, view.ty = b at permitted
      cases permitted
    · rfl
  simp only [Proc.isFreshSuccessResult,Bool.and_eq_true,Bool.not_eq_true',and_assoc] at fresh
  simp only [pure_bind] at ok
  obtain ⟨⟨i,j⟩,fields,_⟩ := Result.bind_ok ok
  change Foreign.regionFields (Admission.contract d) records address extent = .ok (i,j) at fields
  obtain ⟨r,mem,layout⟩ := allocation fields
  exact ⟨cb,r,mem,owner,view,i,j,⟨args,noEscape,abi,permitted,⟨live,yes,no⟩,fresh,root⟩,layout,eq_of_beq single⟩

structure Initialization (records : List Record) (d : Proc) (addr item dispose : Slot) : Prop where
  args : d.args = [addr,item,dispose]
  mode : d.foreignMode = .noescape
  direct : d.cCall? = none
  address : addr.ty = .word ∧ addr.methodMode = .input ∧ d.liveOnExit true addr ∧ d.liveOnExit false addr
  transfer : item.live ∧ d.liveOnExit true item = false ∧ d.liveOnExit false item
  fresh : dispose.ty = .word ∧ d.isFreshSuccessResult dispose
  mobile : (item.ty.collectParams (ThreadAccess.transfer.step records)).isSome
  drop : (item.ty.dropParams records).isSome

theorem initializes (ok : Foreign.checkInitialize d records = .ok ()) :
    ∃ a v f, Initialization records (Admission.contract d) a v f := by
  unfold Foreign.checkInitialize Foreign.checkResidentType at ok
  split at ok <;> try contradiction
  rename_i a v f args
  dsimp only at ok
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  rename_i shape stored
  simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,and_assoc,Option.isNone_iff_eq_none,Bool.not_eq_true'] at shape stored
  obtain ⟨_,abi,mode,addr,input,yes,no,live,taken,kept,word,fresh⟩ := shape
  exact ⟨a,v,f,args,mode,abi,⟨addr,input,yes,no⟩,⟨live,taken,kept⟩,⟨word,fresh⟩,stored.1,stored.2⟩

def Retained (d : Proc) (item : Slot) : Prop :=
  item.methodMode = .input ∧ d.liveOnExit true item ∧ d.liveOnExit false item

inductive Location (d : Proc) : Prop where
  | address (args : d.args = [item,addr])
      (source : Foreign.oneObject item.ty = true ∨ item.ty.byteCarrier = .bytes)
      (kept : Retained d item) (fresh : addr.ty = .word ∧ d.isFreshSuccessResult addr)
  | reference (args : d.args = [owner,addr,item])
      (anchor : Foreign.oneObject owner.ty ∧ Retained d owner)
      (address : addr.ty = .word ∧ Retained d addr)
      (fresh : Foreign.oneObject item.ty ∧ d.isFreshSuccessResult item ∧ item.exactRoot? = some owner.name)

def Located (d : Proc) : Prop := d.foreignMode = .noescape ∧ d.cCall? = none ∧ Location d

theorem locates (ok : Foreign.checkLocation d = .ok ()) : Located (Admission.contract d) := by
  unfold Foreign.checkLocation at ok
  dsimp only at ok
  split at ok <;> try contradiction
  rename_i route
  simp only [Bool.and_eq_true,beq_iff_eq,Option.isNone_iff_eq_none] at route
  refine ⟨route.2,route.1.2,?_⟩
  simp only [pure_bind] at ok
  split at ok <;> try contradiction
  all_goals
    split at ok <;> try contradiction
    rename_i args shape
    simp only [Foreign.locationInput,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq,and_assoc] at shape
  · obtain ⟨source,input,yes,no,word,fresh⟩ := shape
    exact .address args source ⟨input,yes,no⟩ ⟨word,fresh⟩
  · obtain ⟨ref_,input,yes,no,word,next,kept,rest,fresh⟩ := shape
    exact .reference args ⟨ref_,input,yes,no⟩ ⟨word,next,kept,rest⟩ fresh

structure Measurement (d : Proc) (witness size alignment : Slot) : Prop where
  args : d.args = [witness,size,alignment]
  mode : d.foreignMode = .noescape
  direct : d.cCall? = none
  element : ∃ t, witness.ty = .ref (.buf t)
  retained : Retained d witness
  sizeWord : size.ty = .word ∧ d.isFreshSuccessResult size
  alignmentWord : alignment.ty = .word ∧ d.isFreshSuccessResult alignment

theorem measures (ok : Foreign.checkLayout d = .ok ()) :
    ∃ w s a, Measurement (Admission.contract d) w s a := by
  unfold Foreign.checkLayout at ok
  split at ok <;> try contradiction
  rename_i w s a args
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  rename_i t elem shape
  simp only [Foreign.locationInput,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,and_assoc,Option.isNone_iff_eq_none] at shape
  obtain ⟨_,abi,mode,input,yes,no,word,fresh,last⟩ := shape
  exact ⟨w,s,a,args,mode,abi,⟨t,elem⟩,⟨input,yes,no⟩,⟨word,fresh⟩,last⟩

private theorem declaration (ok : Check.checkDecl p d mode = .ok ())
    (leaf : d.nativeLeaf = some (.region address extent)) :
    (if address == "initialize" && extent == "-" then Foreign.checkInitialize d p.records
     else if address == "construct" && extent == "-" then Foreign.checkRegionWorker d address
     else if address == "location" && extent == "-" then Foreign.checkLocation d
     else if address == "layout" && extent == "-" then Foreign.checkLayout d
     else if address == "edit" && extent == "-" then Foreign.checkRegionWorker d address
     else Foreign.checkRegion d p.records address extent) = .ok () := by
  unfold Check.checkDecl at ok
  simp only [leaf,Bool.false_eq_true,if_true,if_false,pure_bind] at ok
  repeat' obtain ⟨_,header,ok⟩ := Result.bind_ok ok
  simpa only [Foreign.checkInstruction,leaf] using header

/-- Every substituted position describes the same live/value mask and
    positional origins. Replaced positions address edits retained on both exits. -/
def Corresponds (a b : Methods.Formal) : Prop :=
  a = b ∨ (a = {b with ty := .word} ∧ b.entry ∧ b.yes ∧ b.no ∧ !b.ty.isScalar)

theorem edit_pair (ok : Foreign.editPair a b r t) : Corresponds a b := by
  unfold Foreign.editPair at ok
  split at ok <;> simp only [Bool.and_eq_true,decide_eq_true_eq,and_assoc] at ok
  · exact .inl ok.1
  obtain ⟨_,stored,_,live,yes,no,rfl⟩ := ok
  exact .inr ⟨rfl,live,yes,no,stored⟩

def Edit (d t : Proc) (types : List Ty) : Prop :=
  let a := Methods.formals d []
  let b := Methods.formals t (t.params.zip types)
  a.length = b.length ∧ (a.zip b).any (fun (s,u) => s.ty != u.ty) ∧
    ∀ x ∈ (a.zip b).zipIdx, Corresponds x.1.1 x.1.2

theorem edit_worker (ok : Foreign.checkEditWorker d t types = .ok ()) : Edit d t types := by
  unfold Foreign.checkEditWorker at ok
  dsimp only at ok
  split at ok <;> try contradiction
  rename_i sizes
  simp only [Bool.and_eq_true,beq_iff_eq,and_assoc] at sizes
  refine ⟨sizes.2.2.1, sizes.2.2.2, ?_⟩
  simp only [pure_bind] at ok
  rintro ⟨⟨a,b⟩,i⟩ mem
  have pair := Check.forM_ok ok mem
  dsimp only at pair
  split at pair <;> first | contradiction | exact edit_pair (by assumption)

/-- Find the lexical worker before specialization or method selection. -/
private theorem scoped_target (ok : Check.checkDecl p d mode = .ok ())
    (route : d.nativeLeaf = some (.region op "-")) (header : Foreign.checkRegionWorker d op = .ok ()) :
    ∃ n ts t, d.callback = some (n,ts) ∧ Check.findProc p n = .ok t ∧
      Foreign.checkDriverCallback d t ts p.records = .ok () := by
  unfold Foreign.checkRegionWorker at header
  split at header <;> try contradiction
  rename_i shape
  simp only [Bool.and_eq_true,and_assoc,Option.isSome_iff_exists] at shape
  obtain ⟨⟨n,ts⟩,cb⟩ := shape.1
  have via := Check.checked_callback ok
  simp only [Check.checkCallbackHeader,cb,Proc.isRegion,route,Bool.or_true,if_true] at via
  obtain ⟨t,found,via⟩ := Result.bind_ok via
  obtain ⟨_,_,via⟩ := Result.bind_ok via
  obtain ⟨_,_,via⟩ := Result.bind_ok via
  exact ⟨n,ts,t,cb,found,via⟩

theorem edit_target (ok : Check.checkDecl p d mode = .ok ())
    (route : d.nativeLeaf = some (.region "edit" "-")) :
    ∃ n ts t, d.callback = some (n,ts) ∧ Check.findProc p n = .ok t ∧ Edit d t ts := by
  obtain ⟨n,ts,t,cb,found,via⟩ := scoped_target ok route (declaration ok route)
  unfold Foreign.checkDriverCallback at via
  obtain ⟨_,_,via⟩ := Result.bind_ok via
  simp only [Proc.isRegion,route,if_true,bind_pure] at via
  exact ⟨n,ts,t,cb,found,edit_worker via⟩

/-- A constructor turns one shared seed into a fresh mobile resident. -/
def Produced (records : List Record) (d t : Proc) (types : List Ty) : Prop :=
  ∃ addr seed disposer arg item : Slot,
    d.args = [addr,seed,disposer] ∧ t.args = [arg,item] ∧
    addr.ty = .word ∧ Foreign.locationInput d addr ∧
    Foreign.oneObject seed.ty ∧ Foreign.locationInput d seed ∧
    arg.ty.subst (t.params.zip types) = seed.ty ∧ Foreign.locationInput t arg ∧
    disposer.ty = .word ∧ d.isFreshSuccessResult disposer ∧ t.isFreshSuccessResult item ∧
    ((item.ty.subst (t.params.zip types)).collectParams (ThreadAccess.transfer.step records)).isSome ∧
    ((item.ty.subst (t.params.zip types)).dropParams records).isSome

theorem producer_worker (ok : Foreign.checkProducer d t types records = .ok ()) : Produced records d t types := by
  unfold Foreign.checkProducer Foreign.checkResidentType at ok
  split at ok <;> try contradiction
  rename_i a b f frame
  split at ok <;> try contradiction
  rename_i arg item args
  dsimp only at ok
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  rename_i shape stored
  simp only [Bool.and_eq_true,beq_iff_eq,and_assoc] at shape stored
  exact ⟨a,b,f,arg,item,frame,args,by simpa only [and_assoc] using And.intro shape.2.2 stored⟩

theorem producer_target (ok : Check.checkDecl p d mode = .ok ())
    (route : d.nativeLeaf = some (.region "construct" "-")) :
    ∃ n ts t, d.callback = some (n,ts) ∧ Check.findProc p n = .ok t ∧ Produced p.records d t ts := by
  obtain ⟨n,ts,t,cb,found,via⟩ := scoped_target ok route (declaration ok route)
  unfold Foreign.checkDriverCallback at via
  obtain ⟨_,_,via⟩ := Result.bind_ok via
  simp only [Proc.isRegion,route,if_true,bind_pure] at via
  exact ⟨n,ts,t,cb,found,producer_worker via⟩

theorem checked (ok : check p = .ok image) (entry : q ∈ image.procs)
    (leaf : q.decl.nativeLeaf = some (.region address extent)) :
    if address == "initialize" && extent == "-" then
      ∃ a v f, Initialization p.records (Admission.contract q.decl) a v f
    else if address == "construct" && extent == "-" then
      ∃ o : Admission.Origin, o.Produces p false {} image ∧
        ∃ n ts t, Check.findProc o.source n = .ok t ∧ Produced o.source.records (Admission.contract q.decl) t ts
    else if address == "location" && extent == "-" then
      Located (Admission.contract q.decl)
    else if address == "layout" && extent == "-" then
      ∃ w s a, Measurement (Admission.contract q.decl) w s a
    else if address == "edit" && extent == "-" then
      ∃ o : Admission.Origin, o.Produces p false {} image ∧
        ∃ n ts t, Check.findProc o.source n = .ok t ∧ Edit (Admission.contract q.decl) t ts
    else ∃ r ∈ image.records, Contract p.records q.decl r address extent := by
  obtain ⟨o,source⟩ := check_bodies ok
  obtain ⟨d,mem,eq⟩ := source.contract entry
  have provider : q.decl.nativeLeaf = d.nativeLeaf := by
    unfold Admission.declaredContract at eq
    split at eq <;> have same := congrArg Proc.nativeLeaf eq <;> exact same
  have selected := provider.symm.trans leaf
  have decl := (Check.local_decl (Check.declaration_local source.declarations mem)).1
  have result := declaration decl selected
  simp only [Admission.declaredContract,selected,Option.isSome_some,Bool.true_or,if_true] at eq
  split <;> rename_i route
  · rw [if_pos route] at result
    rw [eq,←source.records]
    exact initializes result
  rw [if_neg route] at result
  split <;> rename_i produce
  · obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp produce
    rw [eq_of_beq a,eq_of_beq b] at selected
    obtain ⟨n,ts,t,_,found,matched⟩ := producer_target decl selected
    rw [eq]
    exact ⟨o,source,n,ts,t,found,matched⟩
  rw [if_neg produce] at result
  split <;> rename_i location
  · rw [if_pos location] at result
    rw [eq]
    exact locates result
  rw [if_neg location] at result
  split <;> rename_i layout
  · rw [if_pos layout] at result
    rw [eq]
    exact measures result
  rw [if_neg layout] at result
  split <;> rename_i edit
  · obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp edit
    rw [eq_of_beq a,eq_of_beq b] at selected
    obtain ⟨n,ts,t,_,found,matched⟩ := edit_target decl selected
    rw [eq]
    exact ⟨o,source,n,ts,t,found,matched⟩
  rw [if_neg edit] at result
  obtain ⟨_,r,record,frame⟩ := admitted result
  refine ⟨r,(check_records ok).mem_iff.mpr ?_,?_⟩
  · rw [←source.records]
    exact record
  · unfold Contract
    rw [eq,←source.records]
    exact frame

theorem authorized (allow : Exports.Authorized p trusted) (entry : q ∈ p.procs)
    (leaf : q.decl.nativeLeaf = some (.region address extent)) :
    ("region:" ++ q.decl.origin) ∈ trusted ∧
      ∀ r a, Storage.Owns p.records (Storage.slots q) r a → a.callee? = none → r.origin ∈ trusted :=
  ⟨by simpa only [Exports.LeafGrants,leaf] using allow.leaves q entry, fun _ _ => Storage.trusted allow.storage entry⟩

theorem disposer (allow : Exports.Authorized p trusted) (entry : q ∈ p.procs)
    (record : r ∈ p.records) (frame : Contract records q.decl r address extent) (hook : r.disposer = some sym)
    (host : StorageProvider.worker? sym = none) :
    q.decl.origin ∈ trusted := by
  obtain ⟨owner,view,_,_,args,layout,_⟩ := frame
  obtain ⟨types,name⟩ := layout.owner
  have ty : owner.ty.referent = .named r.name types := by simpa [args.args] using name
  have slot : owner ∈ q.decl.slots := by
    have eq : q.decl.args = [owner,view] := args.args
    simp [Proc.slots,eq]
  have stored : Storage.Stored p.records (Storage.slots q) owner.ty :=
    .root (List.mem_map.mpr ⟨owner,slot,rfl⟩)
  have referent : Storage.Stored p.records (Storage.slots q) owner.ty.referent := by
    unfold Ty.referent
    split
    · rename_i arg eq
      rw [eq] at stored
      exact .step stored rfl List.mem_cons_self
    · exact stored
  have own : Storage.Owns p.records (Storage.slots q) r (.dispose sym) :=
    ⟨record,by simp [StorageProvider.ofRecord,hook],.named r.name types,
      ty ▸ referent,rfl⟩
  have same : r.origin = q.decl.origin := layout.origin
  rw [←same]
  exact Storage.trusted allow.storage entry own host

end ViveProofs.Packages.Grants.Region
