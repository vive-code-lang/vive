-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Packages.Resolution.Installation
import Vive.Core.SourceScope.Visibility

/-! Every new implementation installed by method linking has an exact
    lexical derivation from one checked source binding. Every input
    binding contributes its implementation to the finished table. -/
namespace ViveProofs.Packages.Resolution
open Vive.Core Methods

structure Authorizes (records : List Record) (scope : ProcedureScope) (b : MethodBinding)
    (name : String) (item : Binding) (m dest : Proc) : Prop where
  method : scope.resolveBinding b.origin b.method b.methodIssuer? = .ok m
  name : m.name = name
  target : scope.resolveBinding b.origin b.target b.targetIssuer? = .ok dest
  arguments : ∃ receiver, OpenArguments b m receiver
  owner : CanBind records b m
  frame : Fits records b m dest
  access : ReadOnly m dest
  entry : Supplies b dest item

/-- Private operands remain local to their own issuing files even
    when the implementation belongs to a third module. -/
theorem Authorizes.issued (h : Authorizes records scope b key item m dest) :
    (∀ f, b.methodIssuer? = some f → m.origin = f ∧ m.isPrivate) ∧
    (∀ f, b.targetIssuer? = some f → dest.origin = f ∧ dest.isPrivate) := by
  have bound {n issuer q f} (read : scope.resolveBinding b.origin n issuer = .ok q)
      (selected : issuer = some f) : q.origin = f ∧ q.isPrivate := by
    rw [selected] at read
    obtain ⟨origin,hidden,_⟩ := ProcedureScope.resolveAt_private (site := b.origin) read
    exact ⟨origin,hidden⟩
  exact ⟨fun _ => bound h.method,fun _ => bound h.target⟩

def Local (p : Program) (scope : ProcedureScope) (b : MethodBinding) (name : String) (item : Binding) :=
  ∃ m dest, Authorizes p.records scope b name item m dest

theorem Supplies.unique (a : Supplies b dest i) (c : Supplies b dest j) : i = j := by
  cases a <;> cases c <;> simp_all

theorem Local.unique (a : Local p scope b n i) (c : Local p scope b k j) : n = k ∧ i = j := by
  obtain ⟨m,d,h⟩ := a
  obtain ⟨m',d',s⟩ := c
  cases Except.ok.inj (h.method.symm.trans s.method)
  cases Except.ok.inj (h.target.symm.trans s.target)
  exact ⟨h.name.symm.trans s.name,h.entry.unique s.entry⟩

theorem Local.nonempty (h : Local p scope b n (.tuple ts t)) : ts ≠ [] := by
  obtain ⟨m,_,rule⟩ := h
  have can := rule.owner
  obtain ⟨_,arity,_⟩ := rule.arguments
  cases rule.entry
  rename_i fixed _
  intro empty
  unfold CanBind at can
  split at can
  · simp [empty] at can
  · have need := can.1
    simp [empty,fixed] at arity
    exact need (List.length_eq_zero_iff.mp arity.symm)

private theorem bind_local {p : Program} (found : scope.resolveBinding b.origin b.method b.methodIssuer? = .ok m)
    (hit : bindImplementation (RecordIndex.prepare p.records) scope tab b m = .ok item) :
    Local p scope b m.name item ∧ ∀ asked,
      Offered (Binding.insert (tab.row m) item) asked ↔ asked = item ∨ Offered (get tab.rows.table m.name) asked := by
  obtain ⟨recv,args,hit⟩ := Result.bind_ok hit
  obtain ⟨_,owns,hit⟩ := Result.bind_ok hit
  obtain ⟨dest,read,hit⟩ := Result.bind_ok hit
  obtain ⟨_,shape,rest⟩ := Result.bind_ok hit
  have open_ := (receiver_iff _ _).mp args
  have valid := fits shape
  obtain ⟨access,entry⟩ := installed rest open_ valid.family
  refine ⟨⟨m,dest,found,rfl,read,⟨recv,open_⟩,(owner_iff _ _ _).mp owns,valid,access,entry⟩,?_⟩
  intro asked
  rw [Binding.insertion]
  unfold get
  change (_ ∨ Offered ((tab.rows.table.lookup m.name).getD _) asked) ↔ _
  cases tab.rows.table.lookup m.name <;> cases asked <;> rfl

private theorem new_record (old : MethodTable) (k : String) (r : ProcedureBindings)
    (adds : ∀ asked, Offered r asked ↔ asked = item ∨ Offered (get old k) asked) :
    ∀ n i, Offered (get ((k,r)::old.filter (·.1 != k)) n) i ↔
      (n = k ∧ i = item) ∨ Offered (get old n) i := by
  intro n i
  unfold get
  rw [MethodTable.lookup_replace]
  by_cases e : n = k
  · subst n
    simpa [get] using adds i
  · simp [e]

def Derived (p : Program) (scope : ProcedureScope) (bs : List MethodBinding) (n : String) (i : Binding) :=
  ∃ b ∈ bs, Local p scope b n i


private def Visible (table : MethodTable) := ∀ n i, Published table n i → Offered (get table n) i

theorem stored_in (use_ : Offered (get table n) i) : Published table n i := by
  cases read : table.lookup n with
  | some v => exact ⟨v,lookup_mem read,by simpa [get,read] using use_⟩
  | none => cases i <;> simp [get,read,Offered] at use_

private theorem Visible.insert (mem : Visible prev) (key : String) (r : ProcedureBindings) :
    Visible ((key,r)::prev.filter (·.1 != key)) := by
  rintro n i ⟨s,m,offer⟩
  unfold get
  rw [MethodTable.lookup_replace]
  rcases List.mem_cons.mp m with eq | m
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    simpa using offer
  · obtain ⟨m,ne⟩ := List.mem_filter.mp m
    have neq : n ≠ key := by simpa using ne
    rw [if_neg neq]
    exact mem _ _ ⟨s,m,offer⟩

private structure Account (p : Program) (scope : ProcedureScope) (initial : MethodTable)
    (bs : List MethodBinding) (state : MethodTable) : Prop where
  visible : Visible initial → Visible state
  each : ∀ b ∈ bs, ∃ n i, Local p scope b n i
  exact_ : ∀ n i, Offered (get state n) i ↔ Derived p scope bs n i ∨ Offered (get initial n) i

private theorem Account.insert (h : Account p scope init bs prev) (ok : Local p scope b k item)
    (add : ∀ n i, Offered (get next n) i ↔ (n = k ∧ i = item) ∨ Offered (get prev n) i)
    (view : Visible prev → Visible next) : Account p scope init (bs++[b]) next := by
  constructor
  · exact fun init_ => view (h.visible init_)
  · intro b' m
    rcases List.mem_append.mp m with m | one
    · exact h.each b' m
    cases List.mem_singleton.mp one
    exact ⟨_,_,ok⟩
  · intro n i
    have at_ : Local p scope b n i ↔ n = k ∧ i = item :=
      ⟨fun x => x.unique ok,fun ⟨a,c⟩ => a ▸ c ▸ ok⟩
    have append : Derived p scope (bs++[b]) n i ↔ Derived p scope bs n i ∨ Local p scope b n i := by
      simp [Derived,or_and_right,exists_or]
    rw [add,h.exact_,append,at_]
    simp only [or_assoc,or_left_comm]

private theorem initial (ds : List Proc) (imports : MethodTable) :
    let defaults := Methods.localSignatures ds (Rows.of imports)
    Account p scope imports [] (imports ++ defaults) := by
  intro defaults
  refine ⟨?_,by simp,fun n i => ?_⟩
  · rintro ready n i ⟨r,m,offer⟩
    rcases List.mem_append.mp m with m | m
    · have hit := ready n i ⟨r,m,offer⟩
      cases prev : imports.lookup n with
      | none => simp [get,prev] at hit; cases i <;> contradiction
      | some q => simpa [get,List.lookup_append,prev] using hit
    · obtain ⟨_,_,value⟩ := List.mem_filterMap.mp m
      split at value
      · cases value; cases i <;> contradiction
      · contradiction
  simp only [Derived,List.not_mem_nil,false_and,exists_false,false_or,get,List.lookup_append]
  cases imports.lookup n with
  | some r => rfl
  | none =>
    cases h : defaults.lookup n with
    | none => rfl
    | some r =>
      obtain ⟨d,_,hit⟩ := List.mem_filterMap.mp (lookup_mem h)
      split at hit
      · cases hit; rfl
      · contradiction

private theorem account (ran : Methods.link p scope imports = .ok table) :
    Account p scope imports p.bindings table := by
  unfold Methods.link at ran
  obtain ⟨result,loop,last⟩ := Result.bind_ok ran
  have eq : result.rows.table = table := by
    dsimp only at last
    split at last
    · cases last; rfl
    · obtain ⟨_,_,last⟩ := Result.bind_ok last
      exact Except.ok.inj last
  subst table
  refine ProcedureScope.scan_prefix (prior := []) (state := Registry.of ((Rows.of imports).append _))
    (fun prior state => Account p scope imports prior state.rows.table) ?_ (initial scope.procs imports) loop
  intro prior b state ack ok hit
  obtain ⟨⟨_,_⟩,first,hit⟩ := Result.bind_ok hit
  obtain ⟨m,read,rest⟩ := Result.bind_ok (Result.of_mapError first)
  obtain ⟨impl,made,done⟩ := Result.bind_ok rest
  cases done
  cases hit
  obtain ⟨rule,offers⟩ := bind_local read made
  exact ⟨_,rfl,ok.insert rule (new_record _ _ _ offers) (fun v => v.insert _ _)⟩

theorem all_local (ran : Methods.link p scope imports = .ok table) (mem : b ∈ p.bindings) :
    ∃ n i, Local p scope b n i ∧ Offered (get table n) i := by
  have facts := account ran
  obtain ⟨n,i,ok⟩ := facts.each _ mem
  exact ⟨n,i,ok,(facts.exact_ _ _).mpr (.inl ⟨b,mem,ok⟩)⟩

theorem installed_iff (ran : Methods.link p scope imports = .ok table) :
    Offered (get table n) i ↔ Derived p scope p.bindings n i ∨ Offered (get imports n) i :=
  (account ran).exact_ _ _

theorem authored_iff (ran : Methods.link p scope imports = .ok table) (unique : imports.Unique) :
    Published table n i ↔ Derived p scope p.bindings n i ∨ Published imports n i := by
  have visible : Visible imports := fun _ _ h => (Catalog.before unique).mp h
  have full : Published table n i ↔ Offered (get table n) i := ⟨(account ran).visible visible _ _,stored_in⟩
  rw [full,installed_iff ran,Catalog.before unique]

end ViveProofs.Packages.Resolution
