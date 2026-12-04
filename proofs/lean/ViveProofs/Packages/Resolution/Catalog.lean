-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Package.Names
import ViveProofs.Packages.Enumeration

/-! Every implementation tuple, receiver override and family in a
    linked method table comes from an input package. Merging compatible
    packages keeps all their implementations, including diamond imports. -/
namespace ViveProofs.Packages.Resolution
open Vive.Core Vive.Compiler.Package

instance : LawfulBEq InterfaceImpl where
  rfl := by
    rintro ⟨params,associated,target⟩
    change (params == params && (associated == associated && target == target)) = true
    simp
  eq_of_beq := by
    rintro ⟨params,associated,target⟩ ⟨ps,ts,n⟩ h
    change (params == ps && (associated == ts && target == n)) = true at h
    simpa [and_assoc] using h

inductive Binding where
  | tuple (types : List Ty) (target : String)
  | receiver (type : Ty) (target : String)
  | family (name : String) (target : InterfaceImpl)

def Offered (row : ProcedureBindings) : Binding → Prop
  | .tuple ts target => (ts,target) ∈ row.targets
  | .receiver ty target => (ty,target) ∈ row.receivers
  | .family n target => (n,target) ∈ row.families

def Stored (row : ProcedureBindings) : Binding → Prop
  | .tuple ts target => row.targets.lookup ts = some target
  | .receiver ty target => row.receivers.lookup ty = some target
  | .family n target => row.families.lookup n = some target

def Published (methods : MethodTable) (key : String) (offer : Binding) :=
  ∃ row, (key,row) ∈ methods ∧ Offered row offer

def get (table : MethodTable) (name : String) := (table.lookup name).getD {hasDefault := false}

private theorem flag (t : MethodTable) (n : String) :
    (get t n).hasDefault = ((t.lookup n).map (·.hasDefault)).getD false := by
  unfold get
  cases t.lookup n <;> rfl

structure Catalog (raw table : MethodTable) : Prop where
  default_ : ∀ n, (table.lookup n).map (·.hasDefault) = (raw.lookup n).map (·.hasDefault)
  agrees : ∀ n row, (n,row) ∈ raw → (get table n).hasDefault = row.hasDefault
  values : ∀ n b, Offered (get table n) b ↔ Published raw n b
  stored : ∀ n b, Stored (get table n) b ↔ Published raw n b

theorem lookup_mem [BEq α] [LawfulBEq α] {xs : List (α × β)} (hit : xs.lookup k = some v) : (k,v) ∈ xs := by
  obtain ⟨l,r,eq,_⟩ := List.lookup_eq_some_iff.mp hit
  rw [eq]; simp

private structure Joined [BEq α] (old added out : List (α × β)) : Prop where
  values : ∀ k v, (k,v) ∈ out ↔ (k,v) ∈ old ∨ (k,v) ∈ added
  stored : ∀ k v, out.lookup k = some v ↔ old.lookup k = some v ∨ (k,v) ∈ added

private theorem joined [BEq α] [LawfulBEq α] [BEq β] [LawfulBEq β] {old added : List (α × β)}
    (ran : mergeTargets n old added = .ok out) : Joined old added out := by
  obtain ⟨_,loop,done⟩ := Result.bind_ok ran
  cases done
  refine ProcedureScope.scan_prefix (prior := []) (fun pending state => Joined old pending state) ?_ ?_ loop
  · intro prior pair state ack h step
    obtain ⟨key,target⟩ := pair
    cases read : state.lookup key with
    | some other =>
      simp only [read] at step
      split at step
      · rename_i eq
        cases eq_of_beq eq
        cases step
        refine ⟨_,rfl,?_,?_⟩
        · intro k v
          rw [List.mem_append,←or_assoc,←h.values]
          simp only [List.mem_singleton,Prod.mk.injEq]
          exact ⟨.inl,fun x => x.elim id fun ⟨r,s⟩ => by subst k; subst v; exact lookup_mem read⟩
        · intro k v
          rw [List.mem_append,←or_assoc,←h.stored]
          simp only [List.mem_singleton,Prod.mk.injEq]
          exact ⟨.inl,fun x => x.elim id fun ⟨r,s⟩ => by subst k; subst v; exact read⟩
      · contradiction
    | none =>
      simp only [read] at step
      cases step
      refine ⟨_,rfl,?_,?_⟩
      · intro k v
        rw [List.mem_append,←or_assoc,←h.values]
        simp [or_comm]
      · intro k v
        rw [List.mem_append,←or_assoc,←h.stored]
        by_cases eq : k = key
        · simp [eq,read,eq_comm]
        · simp [List.lookup_cons,eq,beq_eq_false_iff_ne.mpr eq]
  · constructor <;> simp

theorem change_key (raw : MethodTable) (name key : String) (row : ProcedureBindings) :
    ((key,row)::raw.filter (·.1 != key)).lookup name = if name = key then some row else raw.lookup name := by
  by_cases eq : name = key
  · simp [eq]
  simp only [List.lookup_cons,beq_eq_false_iff_ne.mpr eq,if_neg eq]
  induction raw with
  | nil => rfl
  | cons p ps ih =>
    obtain ⟨x,r⟩ := p
    by_cases e : x = key
    · simp [e,List.lookup_cons,beq_eq_false_iff_ne.mpr eq,ih]
    · simp [e,List.lookup_cons,ih]

private theorem issued (xs : MethodTable) (n key : String) (row : ProcedureBindings) :
    Published (xs++[(key,row)]) n item ↔ Published xs n item ∨ n = key ∧ Offered row item := by
  simp [Published,or_and_right,exists_or,and_assoc,exists_and_left]

private theorem empty : Catalog [] [] := by
  refine ⟨fun _ => rfl,by simp,?_,?_⟩ <;> intro n b <;> cases b <;> simp [get,Offered,Stored,Published]

private theorem insert (h : Catalog raw table) (key : String) (row : ProcedureBindings)
    (agree : ((table.lookup key).getD {hasDefault := row.hasDefault}).hasDefault = row.hasDefault)
    (targets : Joined (get table key).targets row.targets ts)
    (receivers : Joined (get table key).receivers row.receivers rs)
    (families : Joined (get table key).families row.families fs) :
    let old := (table.lookup key).getD {hasDefault := row.hasDefault}
    let new := {old with targets := ts,receivers := rs,families := fs}
    Catalog (raw ++ [(key,row)]) ((key,new) :: table.filter (·.1 != key)) := by
  intro old new
  have access (n) : get ((key,new) :: table.filter (·.1 != key)) n = if n = key then new else get table n := by
    unfold get
    rw [change_key]
    split <;> rfl
  constructor
  · intro n
    rw [change_key,List.lookup_append]
    have def_ := h.default_ n
    by_cases eq : n = key
    · subst n
      simp only [new,old,if_true,Option.map_some]
      cases e : table.lookup key <;> cases f : raw.lookup key <;> simp_all
    · simp [eq,List.lookup_cons,beq_eq_false_iff_ne.mpr eq,def_]
  · intro n b m
    rw [access]
    rcases List.mem_append.mp m with inside | added
    · have was := h.agrees n b inside
      by_cases same : n = key
      · subst n
        cases found : table.lookup key with
        | none =>
          have old := h.default_ key
          cases prev : raw.lookup key with
          | some v => rw [found,prev] at old; contradiction
          | none => simpa using List.lookup_eq_none_iff.mp prev _ inside
        | some v => simpa [get,new,old,found] using was
      · simpa [same] using was
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj (List.mem_singleton.mp added)
      simpa [new,old] using agree
  · intro n b
    rw [access,issued]
    by_cases same : n = key
    · subst n
      simp only [if_true,true_and,←h.values]
      cases b <;> first | exact targets.values _ _ | exact receivers.values _ _ | exact families.values _ _
    simpa [same] using h.values n b
  · intro n b
    rw [access,issued]
    by_cases same : n = key
    · subst n
      simp only [if_true,true_and,←h.stored]
      cases b <;> first | exact targets.stored _ _ | exact receivers.stored _ _ | exact families.stored _ _
    simpa [same] using h.stored n b

abbrev Images := List Vive.Compiler.Package.Unit

def submitted (units : Images) : MethodTable := units.flatMap (·.methods)

/-- Merging maps the common default flag and all of the
    contributors' explicit implementations into one row. -/
theorem merged (ran : mergeMethods units = .ok methods) : Catalog (submitted units) methods := by
  obtain ⟨_,loop,done⟩ := Result.bind_ok ran
  cases done
  refine ProcedureScope.scan_prefix (prior := []) (fun prior t => Catalog (submitted prior) t) ?_ empty loop
  intro prior u before out h step
  obtain ⟨_,inner,step⟩ := Result.bind_ok step
  cases step
  refine ⟨_,rfl,?_⟩
  have append : submitted (prior ++ [u]) = submitted prior ++ u.methods := by simp [submitted]
  simp only [append]
  refine ProcedureScope.scan_prefix Catalog ?_ h inner
  intro rows pair t next old run
  obtain ⟨n,r⟩ := pair
  dsimp only at run
  split at run <;> try contradiction
  rename_i agreed
  simp only [pure_bind] at run
  obtain ⟨_,ts,run⟩ := Result.bind_ok run
  obtain ⟨_,rs,run⟩ := Result.bind_ok run
  obtain ⟨_,fs,run⟩ := Result.bind_ok run
  cases run
  refine ⟨_,rfl,insert old _ _ ?_ ?_ ?_ ?_⟩
  · exact eq_of_beq agreed
  · cases e : t.lookup n <;> simp only [get,e,Option.getD_none,Option.getD_some] at ts ⊢ <;> exact joined ts
  · cases e : t.lookup n <;> simp only [get,e,Option.getD_none,Option.getD_some] at rs ⊢ <;> exact joined rs
  · cases e : t.lookup n <;> simp only [get,e,Option.getD_none,Option.getD_some] at fs ⊢ <;> exact joined fs

theorem Catalog.before {table : MethodTable} (distinct : table.Unique) :
    Published table n b ↔ Offered (get table n) b := by
  constructor
  · rintro ⟨r,mem,offer⟩
    cases read : table.lookup n with
    | none => simpa using List.lookup_eq_none_iff.mp read _ mem
    | some x =>
      have same := ProcedureScope.distinct_images distinct (lookup_mem read) mem rfl
      cases same
      simpa [get,read] using offer
  · intro hit
    cases read : table.lookup n with
    | none => cases b <;> simp [get,read,Offered] at hit
    | some row => exact ⟨row,lookup_mem read,by simpa [get,read] using hit⟩

theorem Catalog.compose (first : Catalog raw middle) (second : Catalog middle result) (unique : middle.Unique) :
    Catalog raw result :=
  ⟨fun n => (second.default_ n).trans (first.default_ n),
   fun n b m => by
     rw [flag,second.default_,←flag,first.agrees n b m],
   fun n b => (second.values n b).trans ((Catalog.before unique).trans (first.values n b)),
   fun n b => (second.stored n b).trans ((Catalog.before unique).trans (first.values n b))⟩

theorem coalesced {units : Images} (ok : coalesce units = .ok u) : mergeMethods units = .ok u.methods := by
  obtain ⟨_,_,step⟩ := Result.bind_ok ok
  obtain ⟨_,_,step⟩ := Result.bind_ok step
  obtain ⟨_,_,step⟩ := Result.bind_ok step
  obtain ⟨_,_,step⟩ := Result.bind_ok step
  obtain ⟨_,_,step⟩ := Result.bind_ok step
  obtain ⟨_,methods,done⟩ := Result.bind_ok step
  cases done
  exact methods

theorem imported_catalog (first : coalesce units = .ok u) (read : imported [u] = .ok lib) :
    Catalog (submitted units) lib.methods := by
  have initial := coalesced first
  obtain ⟨_,ok,last⟩ := Result.bind_ok read
  cases last
  apply (merged initial).compose _ (mergeMethods_unique initial)
  simpa [submitted] using merged ok

/-- Coalescing repeated packages and then deserializing the combined
    table preserves exactly the common default and union of bindings. -/
theorem linked (ok : link units = .ok graph) : Catalog (submitted units) graph.methods := by
  obtain ⟨_,merged_,more⟩ := Result.bind_ok ok
  obtain ⟨_,loaded,done⟩ := Result.bind_ok more
  cases done
  rw [ByteLiterals.intern_methods]
  exact imported_catalog merged_ (Vive.Compiler.Package.linkedImports_ok loaded)

theorem from_image : Published (submitted units) name item ↔
    ∃ u ∈ units, ∃ row, (name,row) ∈ u.methods ∧ Offered row item := by
  constructor
  · rintro ⟨row,m,hit⟩
    obtain ⟨u,inside,pub⟩ := List.mem_flatMap.mp m
    exact ⟨u,inside,row,pub,hit⟩
  · rintro ⟨u,m,row,pub,hit⟩
    exact ⟨row,List.mem_flatMap.mpr ⟨u,m,pub⟩,hit⟩

theorem binding_iff (ok : link units = .ok graph) :
    Stored (get graph.methods name) item ↔ ∃ u ∈ units, Published u.methods name item :=
  ((linked ok).stored name item).trans from_image

end ViveProofs.Packages.Resolution
