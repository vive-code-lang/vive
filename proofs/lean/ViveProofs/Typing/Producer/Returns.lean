-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.ReturnAdmission
import Vive.Core.Check.Flow.Access
import ViveProofs.Typing.Producer.Inferred

/-! A return checked by the compiler describes the public formal
    occupancy and sources at that exit. These judgments use the
    principal contexts recovered from actual source expansions. -/
namespace ViveProofs.Typing.Producer
open Vive.Core Vive.Core.Typing
open Check.ReturnAdmission (formal_present formal_origin local_vacant)

def wants (d : Proc) (ok : Bool) := d.args.map (d.liveOnExit ok)

theorem Issued.wants (made : Issued q c t) (names : ExitNames q.decl) :
    Producer.wants c.scope.decl ok = Producer.wants q.decl ok := by
  have eq := congrArg (fun d => Producer.wants d ok) made.visible
  change Producer.wants (ValueInputs.bodyScope q.decl) ok = Producer.wants c.scope.decl ok at eq
  exact eq.symm.trans (names ok)

theorem Issued.exit (made : Issued q c t) (names : ExitNames q.decl)
    {i : Nat} (public_ : q.decl.args[i]? = some a) (formal : c.scope.decl.args[i]? = some b) :
    c.scope.decl.liveOnExit ok b = q.decl.liveOnExit ok a := by
  have eq := congrArg (fun xs : List Bool => xs[i]?) (made.wants (ok:=ok) names)
  simpa [Producer.wants,public_,formal] using eq

theorem holds_iff (inside : i < f.size) : Holds f i v ↔ f[i]!.present = some v :=
  Check.Flow.AccessFacts.holds_iff inside

private theorem formal_slot {d : Proc} {i : Nat} (h : d.args[i]? = some arg) : d.slots[i]! = arg := by
  have bound := (List.getElem?_eq_some_iff.mp h).1
  simp only [getElem!_def,Proc.slots,List.getElem?_append_left bound,h]

private theorem local_slot {d : Proc} {i : Nat} (h : d.locals[i]? = some arg) : d.slots[d.args.length+i]! = arg := by
  have past := Nat.le_add_right d.args.length i
  simp only [getElem!_def,Proc.slots,List.getElem?_append_right past,Nat.add_sub_cancel_left,h]

theorem Issued.atSlot (made : Issued q c t) : Check.slotAt c.scope.decl i = c.scope.slot i := by
  rw [←Check.indexedSlot,scope_slot made.recorded.trace.configured]
  simp [getElem!_def]

private theorem Issued.returned (made : Issued q c t) (names : Names q.decl)
    (records : Check.SameLookup c.scope.program.records p.records)
    (done : Check.checkReturn c.scope.decl f ok c.scope.program.records = .ok ()) (i : Nat) (inside : i < f.size)
    (raw : c.scope.decl.args[i]? = some arg) (live : c.scope.decl.liveOnExit ok arg) :
    let g := env p q.decl plan
    ∀ want ∈ (g.roots i).toList, f[i]? = some (.loan want) ∨
      ((g.ty i).isWindow ∧ g.windowHomes.Covers (g.ty i).isWindow f want.roots i ∧
        ∀ j ∈ (f[i]?.getD .vacant).parents, (g.ty j).isExclusiveView → (g.roots j).isNone) := by
  intro g want src
  have at_ : c.scope.slot i = arg := (scope_slot made.recorded.trace.configured i).trans (formal_slot raw)
  have named : g.roots i = some want := Option.mem_toList.mp src
  cases origins : arg.origins with
  | none =>
    have no : g.roots i = none := made.unnamed (by rw [at_,origins])
    rw [no] at named
    contradiction
  | some ns =>
    obtain ⟨v,declared,h⟩ := formal_origin _ _ _ done raw origins live
    have expected : g.roots i = some v := made.declared names (by rw [at_,origins]) declared
    cases Option.some.inj (named.symm.trans expected)
    rcases h with exact_ | ⟨window,covered,unshared⟩
    · left; simpa [inside,getElem!_pos f i inside] using exact_
    right
    have shape : g.ty i = arg.ty := (made.ty i).trans (congrArg (fun x : Slot => x.ty) at_)
    have slots : Check.slotAt c.scope.decl = c.scope.slot := funext fun _ => made.atSlot
    rw [slots,made.windowHomes (plan:=plan) records,←shape] at covered
    refine ⟨shape ▸ window,covered,?_⟩
    intro j parent exclusive
    have lock : (Check.slotAt c.scope.decl j).ty.isExclusiveView := by
      rw [made.atSlot,←made.ty (p:=p) (plan:=plan)]
      exact exclusive
    have parent_ := unshared j (by simpa [inside,getElem!_pos f i inside] using parent) lock
    have no : (c.scope.slot j).origins = none := by simpa [made.atSlot] using parent_
    exact Option.isNone_iff_eq_none.mpr (made.unnamed no)

theorem home_forget (s : Slot) : (Admission.home s).canForget = s.canForget := by
  unfold Admission.home Admission.unpool
  split <;> rfl

private theorem home_literal (s : Slot) : (Admission.home s).byteSource.isSome = s.byteSource.isSome := by
  unfold Admission.home Admission.unpool
  split <;> try rfl
  rename_i v h
  cases src : s.byteSource
  · simp [Slot.byteLiteral,src] at h
  rfl

/-- Successful checking of a return entails its full declarative
    rule under the issued public slot layout. -/
theorem Issued.returns (made : Issued q c t) (names : Names q.decl) (exits : ExitNames q.decl)
    (records : Check.SameLookup c.scope.program.records p.records) (forget : Check.MergeableFrame (env p q.decl plan).slots init) (width : f.size = q.decl.slots.length)
    (done : Check.checkReturn c.scope.decl f ok c.scope.program.records = .ok ()) : Returns (env p q.decl plan) f ok := by
  let d := c.scope.decl
  let g := env p q.decl plan
  rintro ⟨s,i⟩ mem
  have site : q.decl.slots[i]? = some s := by simpa [env] using List.mem_zipIdx_iff_getElem?.mp mem
  have here : q.decl.slots[i]! = s := by simp [getElem!_def,site]
  have bound := (List.getElem?_eq_some_iff.mp site).1
  have inside : i < f.size := width.symm ▸ bound
  dsimp only [env,Prod.fst,Prod.snd]
  by_cases formal : i < q.decl.args.length
  · simp only [if_pos formal]
    have public_ : q.decl.args[i]? = some s := by rwa [Proc.slots,List.getElem?_append_left formal] at site
    have before : i < d.args.length := made.args.symm ▸ formal
    have raw : d.args[i]? = some d.args[i] := by simp [before]
    have want := made.exit (ok:=ok) exits public_ raw
    rw [←want]
    refine ⟨(holds_iff inside).mpr (formal_present _ _ _ done raw), fun live_ => ?_⟩
    have ty : g.ty i = s.ty := by rw [Env.ty,slot_eq,here]
    rw [←ty]
    exact made.returned names records done i inside raw live_
  simp only [if_neg formal]
  have len : d.slots.length = q.decl.slots.length := (Admission.layout_size made.layout).symm
  have nArgs : d.args.length = q.decl.args.length := made.args
  let j := i-d.args.length
  have shift : d.args.length + j = i := by dsimp [j]; omega
  have before : j < d.locals.length := by
    simp only [Proc.slots,List.length_append] at len bound
    omega
  have raw : d.locals[j]? = some d.locals[j] := by simp [before]
  have old := local_slot raw
  rw [shift] at old
  have layout : Admission.home s = Admission.home d.locals[j] := by
    rw [←here,←old]
    exact Admission.layout_home made.layout i
  by_cases scalar : d.locals[j].canForget
  · have can : s.canForget := by rwa [←home_forget,layout,home_forget]
    have valid := forget.2 i (by simpa [env] using bound)
    have use_ : (env p q.decl plan).slots[i]! = s := by simp [getElem!_def,env,site]
    rw [use_] at valid
    exact .inl (valid.forget can).1
  by_cases bytes : d.locals[j].byteSource.isSome
  · right; left
    rwa [←home_literal,layout,home_literal]
  right; right
  have vacant := local_vacant d f ok done raw (by simpa using scalar) (by simpa using bytes)
  rw [shift] at vacant
  exact (holds_iff inside).mpr (by rw [vacant]; rfl)

private theorem checked_exit (sent : Issued q c t) (at_ : t pc = some row) (fetch : q.code[pc]? = some (.ret ok)) :
    Check.checkReturn c.scope.decl row.live ok c.scope.program.records = .ok () := by
  obtain ⟨r,mapped⟩ := sent.graph pc
  obtain ⟨ins,found,eq⟩ := Option.map_eq_some'.mp (mapped.symm.trans fetch)
  cases ins <;> try contradiction
  cases eq
  obtain ⟨xs,send⟩ := (sent.recorded.checked pc _ at_).sends
  simp only [getElem!_def,found] at send
  cases send
  assumption

theorem Links.returned (links : Links p q c) (sent : Issued q c t)
    (here : t pc = some row) (fetch : q.code[pc]? = some (.ret ok)) :
    Returns (env p q.decl plan) row.live ok := by
  have width := (sent.masks (Array.getElem?_eq_some_iff.mp fetch).1 here).width
  exact sent.returns links.origins links.exits links.records links.initial width (checked_exit sent here fetch)

theorem Links.returns (links : Links p q c) (sent : Issued q c t)
    (hit : assignment facts t pc = some point) (fetch : q.code[pc]? = some (.ret ok)) :
    Returns (env p q.decl plan) point.frame ok := by
  obtain ⟨row,here,rfl⟩ := Option.map_eq_some'.mp hit
  exact links.returned sent here fetch

/-- All transitions are legal inputs to the frame join. A structurally
    reachable operand has been resolved, each operand reached by the
    producer has been typed, and each reached exit meets its signature. -/
structure SiteContract (g : Env) (code : Array Instr) (c : Check.Flow.Config) (t : Check.Flow.Arrivals) : Prop where
  initial : Check.MergeableFrame g.slots (entry g)
  writes : ∀ {pc op y n}, ProcFlow.Visited code pc → code[pc]? = some (.step op y n) → Check.Produces g op
  resolved : ∀ {pc op y n}, ProcFlow.Visited code pc → code[pc]? = some (.step op y n) → Check.OperandScope.Resolved g op
  immediate : ∀ {pc : Nat} {op y n}, code[pc]? = some (.step op y n) → Check.OperandScope.Immediate g op
  operands : ∀ {pc op y n}, Check.Flow.Reaches c pc → code[pc]? = some (.step op y n) → HasOperands g op
  returns : ∀ {pc row ok}, t pc = some row → code[pc]? = some (.ret ok) → Returns g row.live ok

theorem SiteContract.copies (h : SiteContract g code c t) {pc : Nat} (hit : code[pc]? = some (.step op y n)) :
    Check.OperandScope.Copies g op := (h.immediate hit).copies

theorem Links.contract (h : Links p q c) (sent : Issued q c t) : SiteContract (env p q.decl plan) q.code c t := by
  obtain ⟨known,typed⟩ := sent.allocated_types (h.operands plan)
  exact ⟨h.initial,fun _ => h.produces sent,fun _ hit => (known hit).resolved,fun hit => (known hit).immediate,typed,h.returned sent⟩

def ReturnsAt (g : Env) (q : CheckedProc) (a : Flow.AtPC) :=
  ∀ pc point ok, a pc = some point → q.code[pc]? = some (.ret ok) → Returns g point.frame ok

theorem Published.returns (made : Published p) (mem : q ∈ p.procs) (impl : body q) (form : FormedBody p q plan) :
    ∃ a, Reports (env p q.decl plan) q a ∧ ReturnsAt (env p q.decl plan) q a := by
  obtain ⟨_,_,sent,links⟩ := made q mem impl
  obtain ⟨facts,best⟩ := principal_facts (env p q.decl plan) links.graph
  have valid : FormedBody p q plan := form
  exact ⟨_,valid.reports sent links best,fun _ _ _ hit ret => links.returns sent hit ret⟩

theorem files_returns (src : Vive.Compiler.fromFiles files configure = .ok p) (mem : q ∈ p.procs)
    (impl : body q) (form : FormedBody p q plan) :
    ∃ a, Reports (env p q.decl plan) q a ∧ ReturnsAt (env p q.decl plan) q a :=
  (files_published src).returns mem impl form

end ViveProofs.Typing.Producer
