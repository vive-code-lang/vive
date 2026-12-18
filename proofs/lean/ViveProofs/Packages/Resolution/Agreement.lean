-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Packages.Resolution.Priority
import ViveProofs.Packages.Resolution.Catalog

/-! For every request, the linker's concrete selector realizes the
    logical priority on the entire inventory of package contributions. -/
namespace ViveProofs.Packages.Resolution
open Vive.Core Vive.Compiler.Package Vive.Compiler.Correspondence

private def Lists (raw : MethodTable) (name : String) (pick : ProcedureBindings → Option α) (result : Option α) :=
  ∀ v, result = some v ↔ ∃ row, (name,row) ∈ raw ∧ pick row = some v

private theorem read [BEq α] [LawfulBEq α] (pick : ProcedureBindings → List (α × β))
    (h : ∀ v, result = some v ↔ ∃ row, (name,row) ∈ raw ∧ (key,v) ∈ pick row) :
    Lists raw name (fun r => (pick r).lookup key) result := by
  intro v
  constructor
  · intro hit
    obtain ⟨row,mem,uses⟩ := (h v).mp hit
    refine ⟨row,mem,?_⟩
    cases found : (pick row).lookup key with
    | none => simpa using List.lookup_eq_none_iff.mp found _ uses
    | some w =>
      have pub := (h w).mpr ⟨row,mem,lookup_mem found⟩
      exact found.trans (pub.symm.trans hit)
  · rintro ⟨row,mem,has⟩
    exact (h v).mpr ⟨row,mem,lookup_mem has⟩

private theorem Lists.empty {α : Type} : Lists raw n (fun _ => (none : Option α)) none := by simp [Lists]

private theorem Lists.under (h : Lists raw n f value) (same : ∀ r, (n,r) ∈ raw → f r = g r) :
    Lists raw n g value := by
  intro v
  rw [h v]
  constructor <;> rintro ⟨row,m,e⟩ <;> exact ⟨row,m,by simpa [same row m] using e⟩

private theorem Lists.through {value : Option α} (h : Lists raw n f value) (then_ : α → Option β) :
    Lists raw n (fun row => (f row).bind then_) (value.bind then_) := by
  intro v
  simp only [Option.bind_eq_some]
  constructor
  · rintro ⟨a,x,y⟩
    obtain ⟨row,m,found⟩ := (h _).mp x
    exact ⟨row,m,a,found,y⟩
  · rintro ⟨row,m,a,x,y⟩
    exact ⟨a,(h _).mpr ⟨row,m,x⟩,y⟩

private theorem Lists.candidate {α : Type} {find : ProcedureBindings → Option α} {result : Option α} {r : ProcInstance} (h : Lists raw r.name find result) (build : α → ProcInstance) :
    Candidate raw r find build = (fun impl => result.map build = some impl) := by
  funext i
  apply propext
  change Candidate raw r find build i ↔ build <$> result = some i
  rw [Option.map_eq_some]
  constructor
  · rintro ⟨row,m,v,x,y⟩
    exact ⟨v,(h _).mpr ⟨row,m,x⟩,y⟩
  · rintro ⟨v,x,y⟩
    obtain ⟨row,m,val⟩ := (h _).mp x
    exact ⟨row,m,v,val,y⟩

namespace Catalog
variable {linked : MethodTable} (h : Catalog raw linked)
include h

private theorem tuple (n : String) (ts : List Ty) :
    Lists raw n (fun b => b.targets.lookup ts) ((get linked n).targets.lookup ts) :=
  read ProcedureBindings.targets (fun v => h.stored n (.tuple ts v))

private theorem receiver (n : String) (ts : List Ty) :
    Lists raw n (fun b => b.receiverTarget? ts) ((get linked n).receiverTarget? ts) := by
  unfold ProcedureBindings.receiverTarget?
  cases d : (get linked n).hasDefault
  · cases ts with
    | nil => exact Lists.empty.under fun row _ => by simp
    | cons ty ts =>
      have l := read ProcedureBindings.receivers (fun v => h.stored n (.receiver ty v))
      exact l.under (fun r m => by simp [←h.agrees n r m,d])
  · exact Lists.empty.under fun row m => by simp [←h.agrees n row m,d]

omit h in
private def matchFamily (args associated : List Ty) (f : InterfaceImpl) : Option (String × List Ty) := do
  guard (args.length == f.params.length && f.types args == associated)
  return (f.target,args)

private theorem family (n : String) (ts : List Ty) :
    Lists raw n (fun b => b.familyTarget? ts) ((get linked n).familyTarget? ts) := by
  unfold ProcedureBindings.familyTarget?
  cases d : (get linked n).hasDefault
  · cases ts with
    | nil => exact Lists.empty.under fun row _ => by simp
    | cons ty ts =>
      cases ty <;> try exact Lists.empty.under fun row _ => by simp
      rename_i name args
      have facts := read ProcedureBindings.families (fun v => h.stored n (.family name v))
      exact (facts.through (matchFamily args ts)).under (fun r m => by
        simp only [←h.agrees n r m,d,Bool.false_eq_true,↓reduceIte]
        rfl)
  · exact Lists.empty.under fun row m => by simp [←h.agrees n row m,d]

private theorem declared : (∀ b, (n,b) ∉ raw) ↔ linked.lookup n = none := by
  have flag := h.default_ n
  have absent : raw.lookup n = none ↔ linked.lookup n = none := by
    cases x : raw.lookup n <;> cases y : linked.lookup n <;> simp_all
  rw [←absent,List.lookup_eq_none_iff]
  simp
  exact ⟨fun h _ b m e => by cases e; exact h b m,fun h b m => h n b m rfl⟩

private theorem fallback : (∃ b, (n,b) ∈ raw ∧ b.hasDefault) ↔ (get linked n).hasDefault := by
  constructor
  · rintro ⟨b,inside,def_⟩
    rw [h.agrees _ _ inside]
    exact def_
  · intro active
    cases r : raw.lookup n with
    | none =>
      have d := h.default_ n
      cases t : linked.lookup n <;> simp [r,t,get] at *
    | some b => exact ⟨b,lookup_mem r,(h.agrees _ _ (lookup_mem r)) ▸ active⟩

omit h in
private theorem prefer (a b : Option α) :
    Prefer (fun x => a = some x) (fun x => b = some x) = fun x => (a <|> b) = some x := by
  funext x
  cases a <;> simp [Prefer]

omit h in
private theorem when_ (e : Prop) [Decidable e] (i : ProcInstance) :
    (fun x => e ∧ x = i) = fun x => (if e then some i else none) = some x := by
  funext x
  by_cases p : e <;> simp [p,eq_comm]

private def worker (m : MethodTable) (w : ProcInstance) :=
  match m.target? w.name w.types with
  | some n => ProcInstance.mk n []
  | none => w

private theorem applies (w : ProcInstance) :
    Prefer (Exact raw w) (· = w) = (· = worker linked w) := by
  unfold Exact
  rw [(h.tuple w.name w.types).candidate]
  have eq : (get linked w.name).targets.lookup w.types = linked.target? w.name w.types := by
    unfold get MethodTable.target?
    cases linked.lookup w.name <;> rfl
  rw [eq]
  funext i
  unfold Prefer worker
  cases linked.target? w.name w.types <;> simp [eq_comm]

private theorem forward (x : Option ProcInstance) :
    Forward raw (fun w => x = some w) = (fun i => x.map (worker linked) = some i) := by
  funext i
  simp only [Forward,h.applies]
  cases x <;> simp [eq_comm]

/-- Exactly the winners of the package-wide priority relation appear
    in the linker's method selection. In particular, this derives
    coherence from the merge operation itself. -/
theorem resolves (r : ProcInstance) (i : ProcInstance) :
    Resolves raw r i ↔ linked.select r = .ok i := by
  unfold Resolves Plain Exact Receiver Default Family
  rw [(h.tuple r.name r.types).candidate,(h.receiver r.name r.types).candidate,(h.family r.name r.types).candidate]
  simp only [h.forward,h.declared,h.fallback,when_,prefer]
  rw [←Result.toOption_ok]
  dsimp only [MethodTable.select,MethodTable.choice,MethodLookup.choice,MethodTable.direct]
  unfold MethodTable.step ProcedureBindings.choose get
  cases e : linked.lookup r.name with
  | none => simp [Prefer,pure,Except.pure,Except.toOption,eq_comm]
  | some b =>
    simp only [Option.getD_some,reduceCtorEq,if_false]
    simp only [Prefer,false_and,not_false_eq_true,implies_true,true_and,false_or]
    by_cases default_ : b.hasDefault <;> simp only [default_,if_true,if_false]
    all_goals cases b.targets.lookup r.types <;> cases b.receiverTarget? r.types <;> cases b.familyTarget? r.types <;> try rfl
    all_goals simp only [Option.map,MethodChoice.enter,worker, Bool.false_eq_true,if_false,if_true]
    all_goals split <;> rename_i found <;> rw [found] <;> rfl

theorem coherent (r : ProcInstance) : Coherent raw r := by
  intro a b ha hb
  exact Except.ok.inj (((h.resolves r _).mp ha).symm.trans ((h.resolves r _).mp hb))

theorem choose (r : ProcInstance) : Selection.choose raw r = (linked.select r).toOption := by
  have both i := (choose_iff (h.coherent r) (i := i)).trans ((h.resolves r i).trans Result.toOption_ok.symm)
  cases left : Selection.choose raw r <;> cases right : (linked.select r).toOption <;> simp_all

end Catalog
/-- Link admission alone suffices for coherence of the independent
    reader's decision, even before checking the chosen body bounds. -/
theorem package_choice (hit : link units = .ok graph) (r : ProcInstance) :
    Coherent (submitted units) r ∧ Selection.choose (Selection.packages units).bindings r = (graph.methods.select r).toOption :=
  ⟨(linked hit).coherent r,(linked hit).choose r⟩

/-- Receiver and family implementations are ordinary procedures. Once
    the forwarded types are known, entering one makes the same selection
    as a direct call in its defining scope. -/
theorem enters_worker {methods : MethodTable}
    (first : methods.step req ProcedureBindings.receiverTarget? = .forward worker)
    (ordinary : (methods.lookup worker.name).all (·.hasDefault)) :
    methods.select req = methods.select worker := by
  dsimp only [MethodTable.select,MethodTable.choice,MethodLookup.choice,MethodTable.direct]
  rw [first]
  cases row : methods.lookup worker.name
  · simp [MethodTable.step,MethodTable.target?,row]
  rename_i b
  have d : b.hasDefault := by simpa [row] using ordinary
  cases tuple : b.targets.lookup worker.types <;>
    simp [MethodTable.step,MethodTable.target?,row,ProcedureBindings.choose,
      ProcedureBindings.receiverTarget?,d,tuple]

/-- A concrete worker override takes the same target in the executable
    graph and in the safety graph, even when other instances have aliases. -/
theorem worker_override {methods : MethodTable}
    (first : methods.step req ProcedureBindings.receiverTarget? = .forward worker)
    (chosen : methods.target? worker.name worker.types = some n) :
    methods.select req = .ok ⟨n,[]⟩ ∧ AdmissionInstances.callTarget methods names req false = ⟨n,[]⟩ := by
  dsimp only [MethodTable.select,AdmissionInstances.callTarget,MethodTable.choice,MethodLookup.choice,MethodTable.direct]
  simp only [Bool.false_eq_true,if_false,first,MethodChoice.enter,chosen,Option.elim,MethodChoice.resolve,and_self]

def Bounded (p : Checked) (r i : ProcInstance) :=
  i.name ≠ r.name → i.types ≠ [] → ∃ q, p.procedure i.name = .ok q ∧
    ∀ k n, (k,n) ∈ Requirements.bounds q.decl → k.check p.records ((Ty.var n).subst (q.decl.params.zip i.types)) = .ok ()

private theorem bounded_iff (p : Checked) (r i : ProcInstance) :
    p.checkMethodBounds r i = .ok () ↔ Bounded p r i := by
  unfold Checked.checkMethodBounds Bounded
  by_cases equal : i.name = r.name
  · simp [equal,pure,Except.pure]
  by_cases empty : i.types = []
  · simp [empty,pure,Except.pure]
  have test : (i.name != r.name && !i.types.isEmpty) := by simp [equal,empty]
  simp only [test,if_true]
  cases body : p.procedure i.name with
  | error => simp [bind,Except.bind,equal,empty]
  | ok q =>
    simp only [bind,Except.bind,Requirements.checkArguments]
    rw [Result.forM_ok_iff]
    simp [equal,empty]

/-- Actual method selection succeeds precisely at the package-wide
    winner when it satisfies the bounds on forwarded arguments. -/
theorem select_iff (hit : link units = .ok graph) :
    graph.selectMethod r = .ok i ↔ Resolves (submitted units) r i ∧ Bounded graph r i := by
  rw [(linked hit).resolves,←bounded_iff]
  constructor
  · intro h
    obtain ⟨chosen,choice,more⟩ := Result.bind_ok h
    obtain ⟨_,ok,last⟩ := Result.bind_ok more
    cases last
    exact ⟨choice,ok⟩
  · rintro ⟨choice,ok⟩
    simp [Checked.selectMethod,choice,ok,pure,Except.pure,bind,Except.bind]

theorem distinct_implementations (ran : link units = .ok graph)
    (hit : graph.selectMethod r = .ok i) (other : Resolves (submitted units) r j) : j = i :=
  (linked ran).coherent r _ _ other ((select_iff ran).mp hit).1

/-- Agreement on a request and its forwarded offers preserves
    the selected worker and its type arguments. -/
theorem independent (hit : link units = .ok graph) (ok : link more = .ok next)
    (rows : SameOffers (submitted units) (submitted more) r) :
    (graph.methods.select r).toOption = (next.methods.select r).toOption := by
  rw [←(linked hit).choose,←(linked ok).choose]
  exact choose_congr rows ((linked hit).coherent r)

end ViveProofs.Packages.Resolution
