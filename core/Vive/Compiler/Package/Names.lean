-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Package.Admission
import Vive.Core.Check.Decoration
import Vive.Core.Check.MethodNames

/-! The package linker installs one worker per advertised procedure. The
    first declaration sets its position. A later dependency path can supply
    a body at that position, with the same internal name. -/
namespace Vive.Compiler.Package
open Core

def procedureNames (units : List Unit) :=
  ((units.flatMap (·.members)).map (·.signature.name)).eraseDups

private theorem erase_snoc (xs : List String) (n : String) :
    (xs ++ [n]).eraseDups = (if n ∈ xs.eraseDups then xs.eraseDups else xs.eraseDups ++ [n]) := by
  have aux (ds acc : List String) :
      List.eraseDups.loop (ds ++ [n]) acc =
        (if n ∈ List.eraseDups.loop ds acc then List.eraseDups.loop ds acc
          else List.eraseDups.loop ds acc ++ [n]) := by
    induction ds generalizing acc with
    | nil => by_cases eq : n ∈ acc <;> simp [List.eraseDups.loop, eq]
    | cons k ds ih => by_cases eq : k ∈ acc <;> simp [List.eraseDups.loop, eq, ih]
  exact aux xs []

/-- For one advertised key, retain the first member's metadata and
    the first supplied body and effect summary, independently. -/
def Member.retain? (candidates : List Member) : Option Member :=
  candidates.head?.map fun m => {m with
    body := candidates.findSome? (·.body), effects := candidates.findSome? (·.effects)}

def retainedMember? (members : List Member) (key : String) :=
  Member.retain? (members.filter (·.signature.name == key))

private def supplement (first next : Member) :=
  {first with body := first.body.orElse (fun _ => next.body), effects := first.effects.orElse (fun _ => next.effects)}

private theorem merged (h : Member.merge a b = .ok c) : c = supplement a b := by
  unfold Member.merge at h
  repeat' first | obtain ⟨_,_,h⟩ := Result.bind_ok h | split at h
  all_goals cases h
  all_goals rfl

private def record (prior : Option Member) (next : Member) : Member := prior.elim next (supplement · next)

private theorem retain_snoc (xs : List Member) (x : Member) :
    Member.retain? (xs ++ [x]) = some (record (Member.retain? xs) x) := by
  have parts {α : Type} (p : Member → Option α) :
      (xs ++ [x]).findSome? p = (xs.findSome? p).orElse (fun _ => p x) := by
    rw [List.findSome?_append]
    cases xs.findSome? p <;> cases e : p x <;> simp [e,Option.or,Option.orElse]
  simp only [Member.retain?,parts]
  cases xs <;> simp [record,supplement] <;> rfl

private theorem retained_snoc (xs : List Member) (m : Member) (n : String) :
    retainedMember? (xs ++ [m]) n =
      if m.signature.name = n then some (record (retainedMember? xs n) m) else retainedMember? xs n := by
  by_cases eq : m.signature.name = n <;> simp [retainedMember?,eq,retain_snoc]

private abbrev Keyed (m : Member) (key : String) := m.signature.name = key ∧ m.workerName = key

private theorem merged_key (h : Member.merge a b = .ok c) (left : Keyed a n) (right : Keyed b n) :
    Keyed c n := by
  rw [merged h]
  refine ⟨left.1,?_⟩
  simp only [Member.workerName,supplement]
  cases body : a.body with
  | some value => simpa [Member.workerName,body] using left.2
  | none =>
    rw [left.1,← right.1]
    exact right.2.trans right.1.symm

private abbrev Index := Std.HashMap String Member
private structure Directory (table : Index) (order : List String) : Prop where
  unique : order.Nodup
  found : ∀ key, table[key]?.isSome ↔ key ∈ order
  keyed : ∀ key m, table[key]? = some m → Keyed m key

private theorem Directory.insert (inv : Directory table order) (item : Keyed m key) :
    Directory (table.insert key m) (if key ∈ order then order else order ++ [key]) := by
  constructor
  · split
    · exact inv.unique
    · rename_i unused
      refine List.pairwise_append.mpr ⟨inv.unique, by simp, ?_⟩
      intro x mem y same eq
      rw [List.mem_singleton.mp same] at eq
      exact unused (eq ▸ mem)
  · intro n
    rw [Std.HashMap.getElem?_insert]
    by_cases same : key = n
    · subst n
      by_cases used : key ∈ order <;> simp [used]
    · by_cases used : key ∈ order <;> simp [same,Ne.symm same,used,inv.found]
  · intro n member h
    rw [Std.HashMap.getElem?_insert] at h
    split at h
    · rename_i eq
      cases eq_of_beq eq
      cases h
      exact item
    · exact inv.keyed _ _ h

private structure Seen (prior : List Member) (state : MProd Index (Array String)) : Prop where
  dir : Directory state.fst state.snd.toList
  order : state.snd.toList = (prior.map (·.signature.name)).eraseDups
  contents : ∀ n, state.fst[n]? = retainedMember? prior n

private theorem Seen.add (old : Seen prior state) (ok : Keyed v m.signature.name)
    (step : v = record (state.fst[m.signature.name]?) m) :
    Seen (prior ++ [m]) ⟨state.fst.insert m.signature.name v,
      if m.signature.name ∈ state.snd.toList then state.snd else state.snd.push m.signature.name⟩ := by
  constructor
  · have inserted := old.dir.insert ok
    by_cases used : m.signature.name ∈ state.snd.toList <;> simpa [used,Array.push_toList] using inserted
  · simp only [List.map_append,List.map_cons,List.map_nil,erase_snoc,←old.order]
    by_cases used : m.signature.name ∈ state.snd.toList <;> simp [used,Array.push_toList]
  · intro n
    rw [Std.HashMap.getElem?_insert,retained_snoc,←old.contents]
    by_cases e : m.signature.name = n <;> simp [e,step]

private theorem Directory.worker (dir : Directory table order) (mem : k ∈ order) : Keyed table[k]! k := by
  have present : k ∈ table := by simpa using (dir.found k).mpr mem
  exact dir.keyed k _ (Std.HashMap.getElem?_eq_some_getElem! present)

/-- The header keys are the first occurrences in source order. Retention
    and merging preserve the worker identity promised by the header. -/
structure Names (units : List Unit) (combined : Unit) : Prop where
  headers : combined.members.map (·.signature.name) = procedureNames units
  distinct : (procedureNames units).Nodup
  aligned : ∀ m ∈ combined.members, m.workerName = m.signature.name

private theorem selected {keys : List String} {f : String → Member} {g : String → Option Member}
    (pick : ∀ k ∈ keys, g k = some (f k)) : keys.map f = keys.filterMap g := by
  induction keys with
  | nil => rfl
  | cons k ks ih =>
    rw [List.forall_mem_cons] at pick
    simp [pick.1,ih pick.2]

theorem coalesce_exact (done : coalesce units = .ok combined) :
    Names units combined ∧ combined.members = (procedureNames units).filterMap (retainedMember? (units.flatMap (·.members))) := by
  unfold coalesce at done
  obtain ⟨state,loop,finish⟩ := Result.bind_ok done
  have good : Seen ([] ++ units.flatMap (·.members)) state := by
    refine ProcedureScope.scan_prefix Seen ?_ ?_ loop
    · intro prior m st out inv step
      dsimp at step
      split at step
      · rename_i aligned
        have right : Keyed m m.signature.name := ⟨rfl,eq_of_beq aligned⟩
        simp only [pure_bind] at step
        split at step
        · rename_i prev hit
          have mem : m.signature.name ∈ st.snd.toList := (inv.dir.found _).mp (by rw [hit]; rfl)
          obtain ⟨result,added,step⟩ := Result.bind_ok step
          have correct := merged_key added (inv.dir.keyed _ _ hit) right
          have next : result = record (st.fst[m.signature.name]?) m := by rw [hit]; exact merged added
          cases step
          exact ⟨_,rfl,by simpa [mem] using inv.add correct next⟩
        · rename_i miss
          have absent : st.fst[m.signature.name]? = none := by
            cases found : st.fst[m.signature.name]? with
            | none => rfl
            | some prev => exact (miss prev found).elim
          have fresh : m.signature.name ∉ st.snd.toList := by rw [←inv.dir.found,absent]; simp
          have next : m = record (st.fst[m.signature.name]?) m := by rw [absent]; rfl
          cases step
          exact ⟨_,rfl,by simpa [fresh] using inv.add right next⟩
      · contradiction
    · exact ⟨⟨by simp,by simp,by simp⟩,rfl,by simp [retainedMember?,Member.retain?]⟩
  obtain ⟨index,order⟩ := state
  obtain ⟨valid,ordered,sources⟩ := good
  change order.toList = procedureNames units at ordered
  repeat' obtain ⟨_,_,finish⟩ := Result.bind_ok finish
  cases Except.ok.inj finish
  constructor
  · constructor
    · rw [List.map_map,← ordered]
      simpa using (List.map_congr_left (g := id) (fun k mem => (valid.worker mem).1))
    · exact ordered ▸ valid.unique
    · intro m mem
      obtain ⟨key,hit,rfl⟩ := List.mem_map.mp mem
      obtain ⟨signature,worker⟩ := valid.worker hit
      exact worker.trans signature.symm
  · rw [←ordered]
    change order.toList.map (index[·]!) = _
    apply selected
    intro n m
    have ok : n ∈ index := by simpa using (valid.found n).mpr m
    exact (sources n).symm.trans (Std.HashMap.getElem?_eq_some_getElem! ok)

theorem coalesce_names (done : coalesce units = .ok combined) : Names units combined := (coalesce_exact done).1

private theorem imported_workers (h : imported units = .ok lib) :
    lib.members.map (·.checked.decl.name) = (units.flatMap (·.members)).map Member.workerName := by
  obtain ⟨_,_,h⟩ := Result.bind_ok h
  cases Except.ok.inj h
  rw [List.map_map]
  apply List.map_congr_left
  intro m _
  simp only [Function.comp_apply, Member.workerName]
  cases m.body <;> rfl

private theorem intern_names (p : Checked) :
    (ByteLiterals.intern p).procs.map (·.decl.name) = p.procs.map (·.decl.name) := by
  simpa [List.map_map,Function.comp_def,Admission.undecorated,Admission.beforePromising] using
    congrArg (List.map (fun q : CheckedProc => q.decl.name)) (Admission.intern_undecorated p)

theorem link_exact (linked : link units = .ok graph) :
    graph.procs.map (·.decl.name) = procedureNames units ∧ (procedureNames units).Nodup := by
  obtain ⟨combined,first,rest⟩ := Result.bind_ok linked
  obtain ⟨_,loaded,rest⟩ := Result.bind_ok rest
  cases Except.ok.inj rest
  have facts := coalesce_names first
  refine ⟨?_,facts.distinct⟩
  rw [intern_names, List.map_map]
  have opened := imported_workers (linkedImports_ok loaded)
  simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil] at opened
  exact opened.trans ((List.map_congr_left facts.aligned).trans facts.headers)

theorem link_unique (linked : link units = .ok graph) : (graph.procs.map (·.decl.name)).Nodup := by
  obtain ⟨names,unique⟩ := link_exact linked
  rwa [names]

theorem mergeMethods_unique (done : mergeMethods units = .ok table) : table.Unique := by
  obtain ⟨state,loop,last⟩ := Result.bind_ok done
  cases Except.ok.inj last
  refine ProcedureScope.scan_prefix (prior := []) (state := []) (fun _ table => MethodTable.Unique table) ?_ .nil loop
  intro prior u before out inv step
  obtain ⟨_,inner,step⟩ := Result.bind_ok step
  cases step
  refine ⟨_,rfl,ProcedureScope.scan_prefix (prior := []) (fun _ table => MethodTable.Unique table) ?_ inv inner⟩
  intro prev row current next unique hit
  obtain ⟨k,bindings⟩ := row
  dsimp only at hit
  split at hit <;> try contradiction
  simp only [pure_bind] at hit
  obtain ⟨_,_,hit⟩ := Result.bind_ok hit
  obtain ⟨_,_,hit⟩ := Result.bind_ok hit
  obtain ⟨_,_,hit⟩ := Result.bind_ok hit
  cases hit
  exact ⟨_,rfl,unique.replace _ _⟩

theorem link_methodNames (linked : link units = .ok graph) : graph.methods.Unique := by
  obtain ⟨_,_,rest⟩ := Result.bind_ok linked
  obtain ⟨_,loaded,rest⟩ := Result.bind_ok rest
  cases Except.ok.inj rest
  rw [ByteLiterals.intern_methods]
  obtain ⟨_,merged,loaded⟩ := Result.bind_ok (linkedImports_ok loaded)
  cases Except.ok.inj loaded
  exact mergeMethods_unique merged

end Vive.Compiler.Package
