-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Analysis.EraseDups
import Vive.Compiler.Package.Imports
import Vive.Compiler.Correspondence.SummaryEquality
import Vive.Core.Check.Decoration
import Vive.Core.Methods.Names

/-! The package linker installs one worker per advertised procedure. The
    first declaration sets its position. A later dependency path can supply
    a body at that position, with the same internal name. -/
namespace Vive.Compiler.Package
open Core

def procedureNames (units : List Unit) :=
  ((units.flatMap (·.members)).map (·.signature.name)).eraseDups

/-- For one advertised key, retain the agreed signature and call
    summary along with the first supplied body. -/
def Member.retain? (candidates : List Member) : Option Member :=
  candidates.head?.map fun m => {m with body := candidates.findSome? (·.body)}

def retainedMember? (members : List Member) (key : String) :=
  Member.retain? (members.filter (·.signature.name == key))

private def supplement (first next : Member) :=
  {first with body := first.body.orElse (fun _ => next.body)}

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

private abbrev State := MProd (Std.HashMap String Nat) (Array Member)
private def keys (rows : Array Member) := rows.toList.map (·.signature.name)

private def facts (m : Member) := (Normalized.procedure m.signature,m.effects)

private theorem merge_agrees (ok : Member.merge a b = .ok c) :
    facts a = facts b := by
  have same : a.effects = b.effects := by
    apply eq_of_beq
    unfold Member.merge at ok
    repeat' first | assumption | contradiction | split at ok
  unfold Member.merge at ok
  dsimp only at ok
  split at ok
  next good =>
    simp only [Bool.and_eq_true] at good
    exact Prod.ext (eq_of_beq good.1.1.1) same
  next => contradiction

/-- The installed row carries every supplied definition for its key. -/
structure Member.Retains (kept copy : Member) : Prop where
  shared : (Normalized.procedure kept.signature,kept.effects) = (Normalized.procedure copy.signature,copy.effects)
  defined : ∀ b, copy.body.map Normalized.body = some b → kept.body.map Normalized.body = some b

private theorem merge_retains (ok : Member.merge a b = .ok c) : c.Retains a ∧ c.Retains b := by
  have checked {x y : Body} (l : a.body = some x) (r : b.body = some y) :
      Normalized.body x = Normalized.body y := by
    apply eq_of_beq
    unfold Member.merge at ok
    simp only [l,r] at ok
    repeat' first | assumption | contradiction | split at ok
  have agree := merge_agrees ok
  rw [merged ok]
  refine ⟨⟨rfl,?_⟩,⟨agree,?_⟩⟩
  · cases l : a.body <;> simp [supplement,Option.orElse,l]
  · cases l : a.body <;> cases r : b.body <;> simp [supplement,Option.orElse,l,r]
    exact checked l r

private structure Seen (prior : List Member) (s : State) : Prop where
  unique : (keys s.snd).Nodup
  order : keys s.snd = (prior.map (·.signature.name)).eraseDups
  agreed : ∀ x ∈ prior, ∃ i, ∃ h : i < s.snd.size, s.snd[i].Retains x
  lookup : ∀ n, match s.fst[n]? with
    | none => n ∉ keys s.snd ∧ retainedMember? prior n = none
    | some i => ∃ h : i < s.snd.size, Keyed s.snd[i] n ∧ retainedMember? prior n = some s.snd[i]

private theorem Seen.snoc (old : Seen prior s) (m : Member) :
    ((prior ++ [m]).map (·.signature.name)).eraseDups =
      if m.signature.name ∈ keys s.snd then keys s.snd else keys s.snd ++ [m.signature.name] := by
  simp [eraseDups_snoc,old.order]

private theorem Seen.push (old : Seen prior s) (aligned : Keyed m m.signature.name)
    (miss : s.fst[m.signature.name]? = none) :
    Seen (prior ++ [m]) ⟨s.fst.insert m.signature.name s.snd.size,s.snd.push m⟩ := by
  have fresh := old.lookup m.signature.name
  rw [miss] at fresh
  have names : keys (s.snd.push m) = keys s.snd ++ [m.signature.name] := by simp [keys]
  constructor
  · simp only [names]
    refine List.pairwise_append.mpr ⟨old.unique,by simp,?_⟩
    intro a mem b only same
    rw [List.mem_singleton.mp only] at same
    exact fresh.1 (same ▸ mem)
  · rw [old.snoc,names,if_neg fresh.1]
  · intro x mem
    rcases List.mem_append.mp mem with h | h
    · obtain ⟨i,lt,copy⟩ := old.agreed x h
      exact ⟨i,by simp; omega,by simpa [Array.getElem_push,lt] using copy⟩
    · rw [List.mem_singleton.mp h]
      refine ⟨s.snd.size,by simp,?_⟩
      simp [Array.getElem_push]
      exact ⟨rfl,fun _ h => h⟩
  · intro n
    simp only [Std.HashMap.getElem?_insert,retained_snoc,names]
    by_cases same : m.signature.name = n
    · subst n; simpa [fresh.2,record] using aligned
    · have earlier := old.lookup n
      cases hit : s.fst[n]? <;> rw [hit] at earlier
      · simpa [same,Ne.symm same] using earlier
      · obtain ⟨lt,keyed,retained⟩ := earlier
        simp [same,Array.getElem_push,lt,keyed,retained]; omega

private theorem Seen.update (old : Seen prior s) (aligned : Keyed m m.signature.name)
    (hit : s.fst[m.signature.name]? = some i) (lt : i < s.snd.size)
    (add : Member.merge s.snd[i] m = .ok v) :
    Seen (prior ++ [m]) ⟨s.fst,s.snd.set i v⟩ := by
  have prev := old.lookup m.signature.name
  rw [hit] at prev
  obtain ⟨_,left,retained⟩ := prev
  have keyed := merged_key add left aligned
  have present : m.signature.name ∈ keys s.snd :=
    List.mem_map.mpr ⟨s.snd[i],by simp,left.1⟩
  have unchanged {α : Type} (f : Member → α) (kept : f v = f s.snd[i]) :
      (s.snd.set i v).toList.map f = s.snd.toList.map f := by
    rw [←Array.toList_map,←Array.toList_map,Array.map_set,kept]
    apply congrArg Array.toList
    have b : i < (s.snd.map f).size := by simpa
    have same := Array.set_getElem_self b
    rw [Array.getElem_map] at same
    exact same
  have names : keys (s.snd.set i v) = keys s.snd :=
    unchanged (·.signature.name) (keyed.1.trans left.1.symm)
  constructor
  · simpa [names] using old.unique
  · rw [old.snoc,names,if_pos present]
  · intro x mem
    obtain ⟨kept,next⟩ := merge_retains add
    rcases List.mem_append.mp mem with h | h
    · obtain ⟨j,bound,copy⟩ := old.agreed x h
      refine ⟨j,by simpa,?_⟩
      by_cases same : i = j
      · subst j
        simp only [Array.getElem_set,↓reduceIte]
        exact ⟨kept.shared.trans copy.shared,fun b h => kept.defined b (copy.defined b h)⟩
      · simpa [Array.getElem_set,same] using copy
    · rw [List.mem_singleton.mp h]
      exact ⟨i,by simpa,by simpa using next⟩
  · intro n
    simp only [retained_snoc,names]
    by_cases same : m.signature.name = n
    · subst n; simpa [hit,retained,record,lt,←merged add] using keyed
    · have earlier := old.lookup n
      cases entry : s.fst[n]? <;> rw [entry] at earlier
      · simpa [same] using earlier
      · rename_i j
        obtain ⟨bound,other,row⟩ := earlier
        have ne : i ≠ j := fun eq => same (by subst j; exact left.1.symm.trans other.1)
        simpa [same,Array.getElem_set,ne,bound,row] using other

private theorem Seen.kept (old : Seen prior s) (here : m ∈ s.snd.toList) :
    m.workerName = m.signature.name ∧ retainedMember? prior m.signature.name = some m := by
  have found := old.lookup m.signature.name
  cases hit : s.fst[m.signature.name]? <;> rw [hit] at found
  · exact (found.1 (List.mem_map.mpr ⟨m,here,rfl⟩)).elim
  · rename_i i
    obtain ⟨lt,keyed,retained⟩ := found
    obtain ⟨j,bound,row⟩ := List.getElem_of_mem here
    have same : i = j := by
      apply List.getElem?_inj (by simpa [keys] using lt) old.unique
      simp only [keys,List.getElem?_map,getElem?_pos s.snd.toList j bound,row,Option.map_some]
      simp [lt,keyed.1]
    subst j
    change s.snd[i] = m at row
    exact ⟨row ▸ keyed.2,row ▸ retained⟩

/-- The header keys are the first occurrences in source order. Retention
    and merging preserve the worker identity promised by the header. -/
structure Names (units : List Unit) (combined : Unit) : Prop where
  headers : combined.members.map (·.signature.name) = procedureNames units
  distinct : (procedureNames units).Nodup
  copies : ∀ m ∈ units.flatMap (·.members), ∃ v ∈ combined.members, v.Retains m
  aligned : ∀ m ∈ combined.members, m.workerName = m.signature.name

theorem Names.shared (h : Names units combined) (m : Member) (mem : m ∈ units.flatMap (·.members)) :
    ∃ v ∈ combined.members, (Normalized.procedure v.signature,v.effects) = (Normalized.procedure m.signature,m.effects) := by
  obtain ⟨v,hm,c⟩ := h.copies m mem
  exact ⟨v,hm,c.shared⟩

theorem Names.agreed (h : Names units combined) (m : Member) (mem : m ∈ units.flatMap (·.members)) :
    ∃ v ∈ combined.members, Normalized.procedure v.signature = Normalized.procedure m.signature := by
  obtain ⟨v,hm,eq⟩ := h.shared m mem
  exact ⟨v,hm,(Prod.mk.inj eq).1⟩

private theorem selected {items : List Member} {g : String → Option Member}
    (pick : ∀ m ∈ items, g m.signature.name = some m) :
    items = (items.map (·.signature.name)).filterMap g := by
  induction items with
  | nil => rfl
  | cons m ms ih =>
    rw [List.forall_mem_cons] at pick
    simp only [List.map_cons,List.filterMap_cons,pick.1]
    rw [← ih pick.2]

theorem coalesce_exact (done : coalesce units = .ok combined) :
    Names units combined ∧ combined.members = (procedureNames units).filterMap (retainedMember? (units.flatMap (·.members))) := by
  unfold coalesce at done
  obtain ⟨rows,ran,finish⟩ := Result.bind_ok done
  unfold unionWith at ran
  obtain ⟨state,loop,collected⟩ := Result.bind_ok ran
  have good : Seen ([] ++ units.flatMap (·.members)) state := by
    refine ProcedureScope.scan_prefix Seen ?_ ?_ loop
    · intro prior m st out inv step
      simp only [Member.key] at step
      split at step
      · rename_i aligned
        have right : Keyed m m.signature.name := ⟨rfl,eq_of_beq aligned⟩
        cases hit : st.fst[m.signature.name]? with
        | none =>
          simp only [bind,Except.bind,hit,pure,Except.pure] at step
          cases step
          exact ⟨_,rfl,inv.push right hit⟩
        | some i =>
          have old := inv.lookup m.signature.name
          rw [hit] at old
          obtain ⟨lt,_⟩ := old
          simp only [bind,Except.bind,hit,pure,Except.pure,Array.modifyM,lt,↓reduceDIte] at step
          cases add : Member.merge st.snd[i] m <;> rw [add] at step
          · contradiction
          · cases step
            exact ⟨_,rfl,inv.update right hit lt add⟩
      · contradiction
    · exact ⟨by simp [keys],rfl,by simp,by simp [keys,retainedMember?,Member.retain?]⟩
  obtain ⟨index,out⟩ := state
  cases Except.ok.inj collected
  repeat' obtain ⟨_,_,finish⟩ := Result.bind_ok finish
  cases Except.ok.inj finish
  have order : keys out = procedureNames units := good.order
  refine ⟨⟨order,order ▸ good.unique,?_,fun _ m => (good.kept m).1⟩,?_⟩
  · intro m h
    obtain ⟨i,lt,copy⟩ := good.agreed m h
    exact ⟨out[i],by simp,copy⟩
  rw [← order]
  exact selected (fun _ m => (good.kept m).2)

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
  refine ProcedureScope.scan_prefix (prior := []) (state := Methods.Rows.of [])
    (fun _ s => MethodTable.Unique s.table) ?_ .nil loop
  intro prior u before out inv step
  obtain ⟨_,inner,step⟩ := Result.bind_ok step
  cases step
  refine ⟨_,rfl,ProcedureScope.scan_prefix (prior := []) (fun _ s => MethodTable.Unique s.table) ?_ inv inner⟩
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
