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

private abbrev Keyed (m : Member) (key : String) := m.signature.name = key ∧ m.workerName = key

private theorem merged_key (h : Member.merge a b = .ok c) (left : Keyed a n) (right : Keyed b n) :
    Keyed c n := by
  have parts : c.signature = a.signature ∧ c.body = a.body.orElse (fun _ => b.body) := by
    unfold Member.merge at h
    repeat' first | obtain ⟨_,_,h⟩ := Result.bind_ok h | split at h
    all_goals cases h
    all_goals exact ⟨rfl,rfl⟩
  refine ⟨by rw [parts.1,left.1],?_⟩
  simp only [Member.workerName,parts.1,parts.2]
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

private def Seen (prior : List Member) (state : MProd Index (Array String)) :=
  Directory state.fst state.snd.toList ∧ state.snd.toList = (prior.map (·.signature.name)).eraseDups

private theorem Seen.add (old : Seen prior state) (ok : Keyed v m.signature.name) :
    Seen (prior ++ [m]) ⟨state.fst.insert m.signature.name v,
      if m.signature.name ∈ state.snd.toList then state.snd else state.snd.push m.signature.name⟩ := by
  have order := old.2
  have inserted := old.1.insert ok
  simp only [Seen,List.map_append,List.map_cons,List.map_nil,erase_snoc,← order]
  by_cases used : m.signature.name ∈ state.snd.toList
  all_goals simpa [used,Array.push_toList] using inserted



private theorem Directory.worker (dir : Directory table order) (mem : k ∈ order) : Keyed table[k]! k := by
  have present : k ∈ table := by simpa using (dir.found k).mpr mem
  exact dir.keyed k _ (Std.HashMap.getElem?_eq_some_getElem! present)

/-- The header keys are the first occurrences in source order. Retention
    and merging preserve the worker identity promised by the header. -/
structure Names (units : List Unit) (combined : Unit) : Prop where
  headers : combined.members.map (·.signature.name) = procedureNames units
  distinct : (procedureNames units).Nodup
  aligned : ∀ m ∈ combined.members, m.workerName = m.signature.name

theorem coalesce_names (done : coalesce units = .ok combined) : Names units combined := by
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
          have mem : m.signature.name ∈ st.snd.toList := (inv.1.found _).mp (by rw [hit]; rfl)
          obtain ⟨result,merged,step⟩ := Result.bind_ok step
          have correct := merged_key merged (inv.1.keyed _ _ hit) right
          cases step
          exact ⟨_,rfl,by simpa [mem] using inv.add correct⟩
        · rename_i miss
          have fresh : m.signature.name ∉ st.snd.toList := by
            rw [← inv.1.found]
            cases found : st.fst[m.signature.name]? with
            | none => simp
            | some prev => exact (miss prev found).elim
          cases step
          exact ⟨_,rfl,by simpa [fresh] using inv.add right⟩
      · contradiction
    · exact ⟨⟨by simp,by simp,by simp⟩,rfl⟩
  obtain ⟨index,order⟩ := state
  obtain ⟨valid,ordered⟩ := good
  change order.toList = procedureNames units at ordered
  repeat' obtain ⟨_,_,finish⟩ := Result.bind_ok finish
  cases Except.ok.inj finish
  constructor
  · rw [List.map_map,← ordered]
    simpa using (List.map_congr_left (g := id) (fun k mem => (valid.worker mem).1))
  · exact ordered ▸ valid.unique
  · intro m mem
    obtain ⟨key,hit,rfl⟩ := List.mem_map.mp mem
    obtain ⟨signature,worker⟩ := valid.worker hit
    exact worker.trans signature.symm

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
  have opened := imported_workers loaded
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
  obtain ⟨_,merged,loaded⟩ := Result.bind_ok loaded
  cases Except.ok.inj loaded
  exact mergeMethods_unique merged

end Vive.Compiler.Package
