-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Host
import Vive.Core.Result.Lists

/-! Exact record selection and field projection relative to the supplied catalog. -/
namespace ViveProofs.Surface.HostSchemas
open Vive Vive.Surface Vive.Surface.Host
open Analysis.Worklist
open Core.Result (bind_ok)

abbrev Fields := Array (String × Vive.Surface.Ty)

private theorem decoded (root : String) (f : Core.Declarations.ReadableField) :
    (field root f).toOption = (sourceType? f.ty).map (f.name,·) := by
  unfold field sourceType
  cases sourceType? f.ty <;> rfl

/-- The entire field list comes from an available, public host view.
    Both field names and projected types agree in declaration order. -/
theorem projected (read : readFields c root = .ok fields) :
    ∃ n, c.findNominal root = .ok n ∧ n.hostView ∧ available n ∧
      n.fields.map (fun f => (sourceType? f.ty).map (f.name,·)) = fields.toList.map some := by
  unfold readFields at read
  split at read
  · rename_i decl hit
    obtain ⟨n,loaded,read⟩ := bind_ok read
    by_cases view : n.hostView <;> by_cases complete : available n <;>
      simp only [view,complete,↓reduceIte,pure_bind] at read <;> try contradiction
    obtain ⟨rows,parsed,read⟩ := bind_ok read
    cases Except.ok.inj read
    refine ⟨n,by simpa [Provider.Catalog.findNominal,hit] using loaded,view,complete,?_⟩
    have eq := congrArg (List.map Except.toOption) (Core.Result.mapM_ok_iff.mp parsed)
    simpa [List.map_map,Function.comp_def,decoded] using eq
  · contradiction

def Child (fields : Fields) (name : String) :=
  ∃ f ∈ fields, child? f.2 = some name

private theorem queued (fields : Fields) (rest : List String) (name : String) :
    name ∈ enqueue fields rest ↔ name ∈ rest ∨ Child fields name := by
  simp only [Child,enqueue,← Array.foldl_toList,← Array.mem_toList]
  generalize fields.toList = fs
  induction fs generalizing rest with
  | nil => simp
  | cons f xs ih =>
    rw [List.foldl_cons,ih]
    simp only [List.mem_cons,or_and_right,exists_or,exists_eq_left]
    cases child? f.2 <;> simp [eq_comm,or_assoc,or_left_comm]

private def Keeps (old newer : Host.Schemas) :=
  ∀ (key : String) (fs : Fields), old[key]? = some fs → newer[key]? = some fs

private theorem present {s : Host.Schemas} (hit : s[key]? = some fields) : key ∈ s := by
  simp [Std.HashMap.mem_iff_contains,Std.HashMap.contains_eq_isSome_getElem?,hit]

private theorem Keeps.name (preserve : Keeps old newer) (h : key ∈ old) : key ∈ newer := by
  have has : (old[key]?).isSome := by simp [h]
  obtain ⟨_,hit⟩ := Option.isSome_iff_exists.mp has
  exact present (preserve _ _ hit)

def Closed (c : Provider.Catalog) (s : Host.Schemas) (name : String) (fields : Fields) :=
  readFields c name = .ok fields ∧ ∀ k, Child fields k → k ∈ s

private structure Complete (c : Provider.Catalog) (todo : List String) (start out : Host.Schemas) : Prop where
  keeps : Keeps start out
  roots : ∀ k ∈ todo, k ∈ out
  added : ∀ k fs, out[k]? = some fs → start[k]? = some fs ∨ Closed c out k fs

private theorem succeeded (run : Run (visit c) todo start visited answer) (ok : answer = .ok out) :
    Complete c todo start out := by
  induction run with
  | empty =>
    cases Except.ok.inj ok
    exact ⟨fun _ _ h => h,by simp,fun _ _ h => .inl h⟩
  | failed => contradiction
  | @step root rest known next cache history result inspect tail ih =>
    specialize ih ok
    unfold visit at inspect
    simp only [pure_bind] at inspect
    split at inspect
    · rename_i seen
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Except.ok.inj inspect)
      exact ⟨ih.keeps,List.forall_mem_cons.mpr ⟨ih.keeps.name (Std.HashMap.mem_iff_contains.mpr seen),ih.roots⟩,ih.added⟩
    · rename_i fresh
      obtain ⟨fields,read,inspect⟩ := bind_ok inspect
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Except.ok.inj inspect)
      refine ⟨?_,?_,?_⟩
      · intro k fs h
        apply ih.keeps
        by_cases eq : root = k
        · subst k
          exact (fresh (Std.HashMap.mem_iff_contains.mp (present h))).elim
        · simpa [Std.HashMap.getElem?_insert,eq] using h
      · refine List.forall_mem_cons.mpr ⟨ih.keeps.name (by simp),fun k pending => ?_⟩
        exact ih.roots k ((queued ..).mpr (.inl pending))
      · intro k fs h
        rcases ih.added k fs h with prior|added
        · by_cases eq : root = k
          · subst k
            have : fields = fs := by simpa using prior
            subst fs
            exact .inr ⟨read,fun n child => ih.roots _ ((queued ..).mpr (.inr child))⟩
          · exact .inl (by simpa [Std.HashMap.getElem?_insert,eq] using prior)
        · exact .inr added

/-- Checking one more root keeps earlier fields unchanged and closes every
    newly selected record over its borrowed children. -/
theorem extend (ok : collect c old root = .ok s) : root ∈ s ∧
    (∀ (k : String) (fs : Fields), old[k]? = some fs → s[k]? = some fs) ∧
    (∀ k fs, s[k]? = some fs → old[k]? = some fs ∨ Closed c s k fs) := by
  obtain ⟨_,path⟩ := ran ok
  have h := succeeded path rfl
  exact ⟨h.roots root (by simp),h.keeps,h.added⟩

theorem selected (ok : schemas c roots = .ok s) :
    (∀ k ∈ roots, k ∈ s) ∧ ∀ k fs, s[k]? = some fs → Closed c s k fs := by
  obtain ⟨_,path⟩ := ran ok
  have h := succeeded path rfl
  exact ⟨by simpa using h.roots,by simpa using h.added⟩

/-- Follow a borrowed record field or a slice of records from a requested root. -/
inductive Requested (c : Provider.Catalog) (roots : Array String) : String → Prop where
  | root (mem : name ∈ roots) : Requested c roots name
  | child (parent : Requested c roots key) (read : readFields c key = .ok fs)
      (child : Child fs name) : Requested c roots name

private theorem justified (run : Run (visit c) todo start visited answer) (ok : answer = .ok out)
    (pending : ∀ k ∈ todo, Requested c roots k) (prior : ∀ k ∈ start, Requested c roots k) :
    ∀ k ∈ out, Requested c roots k := by
  induction run with
  | empty => cases Except.ok.inj ok; exact prior
  | failed => contradiction
  | @step root rest known next cache history result inspect tail ih =>
    obtain ⟨current,pending⟩ := List.forall_mem_cons.mp pending
    unfold visit at inspect
    simp only [pure_bind] at inspect
    split at inspect
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Except.ok.inj inspect)
      exact ih ok pending prior
    · obtain ⟨fs,read,inspect⟩ := bind_ok inspect
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Except.ok.inj inspect)
      refine ih ok ?_ ?_
      · intro k mem
        rcases (queued ..).mp mem with old|child
        · exact pending k old
        · exact .child current read child
      · intro k hit
        rcases Std.HashMap.mem_insert.mp hit with eq | old
        · cases beq_iff_eq.mp eq; exact current
        · exact prior k old

/-- The selected names are exactly the requested roots and records reachable through their fields. -/
theorem domain (ok : schemas c roots = .ok s) (name : String) : name ∈ s ↔ Requested c roots name := by
  obtain ⟨_,path⟩ := ran ok
  obtain ⟨covered,closed⟩ := selected ok
  refine ⟨justified path rfl (fun _ mem => .root (Array.mem_toList.mp mem)) (by simp) name,?_⟩
  intro need
  induction need with
  | root h => exact covered _ h
  | @child key fs n _ read child ih =>
    have has : (s[key]?).isSome := by simp [ih]
    obtain ⟨fields,hit⟩ := Option.isSome_iff_exists.mp has
    obtain ⟨same,all⟩ := closed _ _ hit
    cases Except.ok.inj (read.symm.trans same)
    exact all _ child

private noncomputable def remaining (c : Provider.Catalog) (known : Host.Schemas) :=
  c.nominals.keys.filter (!known.contains ·)

private theorem progress {c : Provider.Catalog} {known : Host.Schemas}
    (fresh : ¬known.contains name) (read : readFields c name = .ok fs) :
    (remaining c (known.insert name fs)).length < (remaining c known).length := by
  have hit : name ∈ c.nominals := by
    unfold readFields at read
    split at read
    · rename_i decl hit
      simp [Std.HashMap.mem_iff_contains,Std.HashMap.contains_eq_isSome_getElem?,hit]
    · contradiction
  have sub : remaining c (known.insert name fs) = (remaining c known).filter (fun k => !(name == k)) := by
    simp [remaining,List.filter_filter,Std.HashMap.contains_insert,Bool.not_or]
  rw [sub,List.length_filter_lt_length_iff_exists]
  exact ⟨name,by simp [remaining,Std.HashMap.mem_keys,hit,fresh],by simp⟩

private theorem finish (ready : ∀ k, Requested c roots k → ∃ fs, readFields c k = .ok fs)
    (todo : List String) (known : Host.Schemas) (pending : ∀ k ∈ todo, Requested c roots k) :
    ∃ history out, Run (visit c) todo known history (.ok out) := by
  cases head : todo with
  | nil => exact ⟨[],known,.empty⟩
  | cons root rest =>
    rw [head] at pending
    obtain ⟨current,pending⟩ := List.forall_mem_cons.mp pending
    by_cases seen : known.contains root
    · obtain ⟨_,out,r⟩ := finish ready rest known pending
      exact ⟨_,out,.step (by simp [visit,seen,pure,Except.pure]) r⟩
    · obtain ⟨fields,read⟩ := ready _ current
      have queued_ : ∀ k ∈ enqueue fields rest, Requested c roots k := by
        intro k live
        rcases (queued ..).mp live with old|child
        · exact pending k old
        · exact .child current read child
      obtain ⟨_,out,r⟩ := finish ready (enqueue fields rest) (known.insert root fields) queued_
      exact ⟨_,out,.step (by simp [visit,seen,read,pure,Except.pure,bind,Except.bind]) r⟩
termination_by ((remaining c known).length,todo.length)
decreasing_by
  · exact Prod.Lex.right _ (by simp [head])
  · exact Prod.Lex.left _ _ (progress seen read)

/-- Unrelated declarations impose no field requirements. A reachable cycle
    also succeeds if all of its records are available and readable. -/
theorem accepts_iff : (∃ s, schemas c roots = .ok s) ↔
    ∀ k, Requested c roots k → ∃ fs, readFields c k = .ok fs := by
  constructor
  · rintro ⟨s,ok⟩ k needed
    have hit := (domain ok k).mpr needed
    obtain ⟨fs,read⟩ := Option.isSome_iff_exists.mp (show (s[k]?).isSome by simp [hit])
    exact ⟨fs,((selected ok).2 k fs read).1⟩
  · intro ready
    obtain ⟨_,s,r⟩ := finish ready roots.toList {} (fun _ h => .root (Array.mem_toList.mp h))
    exact ⟨s,r.result⟩

/-- The index selects exactly the first matching member of the declared schema. -/
theorem member_eq (s : Host.Schemas) (record member : String) :
    (s.index.member record member).toOption =
      (s[record]?.bind fun rows => (rows.find? (·.1 == member)).map Prod.snd) := by
  rw [FieldIndex.member,Schemas.index,Analysis.Associations.lookup_indexBy]
  cases found : s.toList.find? (fun row => row.1 == record) with
  | none =>
    have missing := Std.HashMap.find?_toList_eq_none_iff_not_mem.mp found
    rw [Std.HashMap.getElem?_eq_none missing]
    rfl
  | some row =>
    have hit := (Std.HashMap.find?_toList_eq_some_iff_getKey?_eq_some_and_getElem?_eq_some.mp found).2
    rw [hit]
    dsimp only [Option.map,Option.bind]
    rw [Schema.agrees]
    dsimp only [indexFields]
    cases row.2.find? (·.1 == member) <;> rfl

end ViveProofs.Surface.HostSchemas
