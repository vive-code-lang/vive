-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Packages.Retention
import ViveProofs.Packages.Naming
import ViveProofs.Surface.RootSelection

/-! Recover the source instance inventory from the graph and symbol table
    produced for a coverage query, executable, or batch of native exports. -/
namespace ViveProofs.Packages.Instances
open Vive.Core KeyLower

def concrete (name : String) : ProcInstance := ⟨name,[]⟩
private def localInstance (q : CheckedProc) := concrete q.decl.name

/-- A reused graph retains its source declarations. A specialized graph
    records the original typed instances in its symbol table, separately
    from additional workers implementing derived key operations. -/
def inventory (graph : Checked) (named : List (ProcInstance × String)) :=
  if named.isEmpty then graph.procs.map localInstance else named.map Prod.fst

private abbrev Names := List (ProcInstance × String)

/-- The name assigned to a concrete root, in the namespace of the
    specialized graph. Source reuse preserves the original spelling. -/
def workerName (named : List (ProcInstance × String)) (name : String) :=
  (named.lookup (concrete name)).getD name

def translated (named : List (ProcInstance × String)) (roots : List String) :=
  roots.map fun n => concrete (workerName named n)

private def Found (p : Checked) (bodies : List CheckedProc) :=
  ∀ q ∈ bodies, p.procedure q.decl.name = .ok q

private abbrev Reuse := MProd (Option (Option Checked)) (List CheckedProc)
private def read (p : Checked) (i : ProcInstance) (s : Reuse) : Result (ForInStep Reuse) := do
  if !i.types.isEmpty then return .done ⟨some none,s.snd⟩
  let q ← p.procedure i.name
  if reusableBody p q then return .yield ⟨none,q::s.snd⟩
  else return .done ⟨some none,s.snd⟩

private theorem identified (all : List ProcInstance)
    (known : Found p rev) (h : forIn all ⟨none,rev⟩ (read p) = .ok s) :
    s.fst = some none ∨ s.fst = none ∧
      s.snd.reverse.map localInstance = rev.reverse.map localInstance ++ all ∧ Found p s.snd := by
  induction all generalizing rev with
  | nil => cases h; simp [known]
  | cons i is ih =>
    rw [List.forIn_cons] at h
    obtain ⟨_,action,done⟩ := Result.bind_ok h
    unfold read at action
    split at action
    · cases action; cases done; exact .inl rfl
    · rename_i concrete_
      simp only [pure_bind] at action
      obtain ⟨q,found,reuse⟩ := Result.bind_ok action
      split at reuse
      · cases reuse
        have types : i.types = [] := by simpa using concrete_
        have name := procedure_name found
        have same : localInstance q = i := by
          cases i; simp_all [localInstance,concrete]
        have add : Found p (q::rev) := List.forall_mem_cons.mpr ⟨name ▸ found,known⟩
        simpa [same,List.append_assoc] using ih add done
      · cases reuse; cases done; exact .inl rfl

private abbrev Status := MProd (Option (Option Checked)) PUnit
private def inspect (q : CheckedProc) (_ : Status) : Result (ForInStep Status) := do
  if ← q.allReachable then return .yield ⟨none,()⟩
  else return .done ⟨some none,()⟩

private theorem status (qs : List CheckedProc) (ran : forIn qs ⟨none,()⟩ inspect = .ok s) :
    s.fst = some none ∨ s.fst = none := by
  induction qs with
  | nil => cases ran; exact .inr rfl
  | cons q qs ih =>
    rw [List.forIn_cons] at ran
    obtain ⟨_,test,done⟩ := Result.bind_ok ran
    obtain ⟨b,_,step⟩ := Result.bind_ok test
    cases b <;> cases step
    · cases done; exact .inl rfl
    · exact ih done

private theorem reused (h : sourceGraph? p all = .ok (some graph)) :
    graph.procs.map localInstance = all ∧ graph = {p with procs := graph.procs} ∧
      Retained p all graph.procs := by
  obtain ⟨r,scan,rest⟩ := Result.bind_ok h
  change forIn all ⟨none,[]⟩ (read p) = .ok r at scan
  rcases identified all (by simp [Found]) scan with stop | ⟨next,eq,known⟩
  · simp only [stop] at rest
    cases rest
  simp only [next, pure_bind] at rest
  obtain ⟨u,check,done⟩ := Result.bind_ok rest
  change forIn r.snd.reverse ⟨none,()⟩ inspect = .ok u at check
  rcases status _ check with stop | next
  · simp only [stop] at done
    cases done
  · simp only [next, pure_bind] at done
    cases done
    refine ⟨eq,rfl,?_,?_⟩
    · change r.snd.reverse.map localInstance = all at eq
      rw [←eq,List.map_map]
      rfl
    · exact fun b m => ⟨b, known _ (List.mem_reverse.mp m), SameCalls.refl _⟩

private theorem assigned (all : List ProcInstance) (entry : String) (symbol : Nat → String) :
    let named := all.mapIdx fun n i => (i,if i == concrete entry then entry else symbol n)
    named.map Prod.fst = all ∧ workerName named entry = entry := by
  intro named
  constructor
  · apply List.ext_getElem <;> simp [named]
  · unfold workerName
    cases eq : named.lookup (concrete entry) with
    | none => rfl
    | some s =>
      obtain ⟨l,r,split,_⟩ := List.lookup_eq_some_iff.mp eq
      have member : (concrete entry,s) ∈ named := by rw [split]; simp
      obtain ⟨j,h,got⟩ := List.mem_iff_getElem.mp member
      simp only [named,List.getElem_mapIdx,Prod.mk.injEq] at got
      simpa [got.1] using got.2.symm

private theorem original_instances (h : ConcreteImage.build p entry all rs = .ok image) :
    image.named.map Prod.fst = all ∧ workerName image.named entry = entry := by
  obtain ⟨_,_,rest⟩ := Result.bind_ok h
  obtain ⟨_,_,done⟩ := Result.bind_ok rest
  cases done
  exact assigned all entry _

private theorem extras (named : Names) (others : List String)
    (available : ∀ n ∈ others, concrete n ∈ named.map Prod.fst) :
    others.filterMap (fun n => (named.lookup (concrete n)).map concrete) = translated named others := by
  induction others with
  | nil => rfl
  | cons n rest ih =>
    obtain ⟨pair,inside,name⟩ := List.mem_map.mp (available n List.mem_cons_self)
    cases hit : named.lookup (concrete n) with
    | none =>
      have lack := List.lookup_eq_none_iff.mp hit pair inside
      simp [name] at lack
    | some s =>
      have more := ih (fun _ mem => available _ (List.mem_cons_of_mem _ mem))
      simp [translated,workerName,hit,more]

private theorem visibility (hidden : Std.HashSet String) (r : Retained p used bodies) :
    Retained p used (if hidden.isEmpty then bodies else bodies.map fun proc =>
      if hidden.contains proc.decl.name then {proc with decl := {proc.decl with isPrivate := true}} else proc) := by
  split
  · exact r
  · exact r.map fun b => by (try dsimp); split <;> exact ⟨rfl,rfl,rfl,rfl⟩

private theorem scope (sources : List (String × Proc)) (r : Retained p used bodies) :
    Retained p used (bodies.map fun proc =>
      match sources.lookup proc.decl.name with
      | some source => {proc with decl := ValueInputs.publicScope proc.decl source}
      | none => proc) := by
  exact r.map fun b => by (try dsimp); split <;> exact ⟨rfl,rfl,rfl,rfl⟩

private theorem pruned (image : ConcreteImage)
    (first : workerName image.named entry = entry)
    (available : ∀ n ∈ others, concrete n ∈ image.named.map Prod.fst)
    (h : image.prune source checked entry others = .ok graph) :
    Workers graph (translated image.named (entry::others)) := by
  obtain ⟨used,found,rest⟩ := Result.bind_ok h
  obtain ⟨bodies,lookups,done⟩ := Result.bind_ok rest
  have search : checked.instancesFrom (translated image.named (entry::others)) = .ok used := by
    change checked.instancesFrom (concrete (workerName image.named entry) :: translated _ _) = _
    rw [first,← extras image.named others available]
    exact found
  have visible := visibility image.privateNames (Retained.read lookups)
  cases flag : (source.procs.filter fun proc => !proc.decl.valueInputs.isEmpty).isEmpty <;>
    simp only [flag,Bool.false_eq_true,↓reduceIte,pure_bind] at done
  · cases done; exact (scope _ visible).workers search
  · cases done; exact visible.workers search

private theorem lowered (h : KeyLower.lowerInstances p entry all false others = .ok (graph,named))
    (unique : all.Nodup) (available : ∀ n ∈ others, concrete n ∈ all) :
    named.map Prod.fst = all ∧ (named.map Prod.snd).Nodup ∧
      workerName named entry = entry ∧ Workers graph (translated named (entry::others)) := by
  have facts : Result.Ensures (fun pair => pair.2.map Prod.fst = all ∧ (pair.2.map Prod.snd).Nodup ∧
      workerName pair.2 entry = entry ∧ Workers pair.1 (translated pair.2 (entry::others))) (KeyLower.lowerInstances p entry all false others) := by
    unfold KeyLower.lowerInstances
    simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, pure_bind, Result.ensures_bind]
    intro rs _ image made
    obtain ⟨names,first⟩ := original_instances made
    have numbered := Naming.numbered made unique
    have keep (g : Checked) (f : Checked) (ok : image.prune p g entry others = .ok f) :=
      pruned image first (by rw [names]; exact available) ok
    repeat' first
      | intro _
      | simp only [Result.ensures_bind,Result.ensures_pure,Result.ensures_throw,pure_bind]
      | exact ⟨names,numbered,first,keep _ _ (by assumption)⟩
      | split
  unfold Result.Ensures at facts
  exact facts _ h

/-- With an entry, generation would name at least the root instance.
    An empty symbol table therefore identifies the reused source graph. -/
theorem reuse_of_unnamed {p : Checked} (h : p.specializeRoots (entry :: rest) = .ok (graph,[])) :
    ∃ all, p.instancesFrom ((entry :: rest).map concrete) = .ok all ∧ sourceGraph? p all = .ok (some graph) := by
  obtain ⟨_,_,h⟩ := Result.bind_ok h
  obtain ⟨all,hit,h⟩ := Result.bind_ok h
  change p.instancesFrom ((entry :: rest).map concrete) = .ok all at hit
  obtain ⟨choice,selected,done⟩ := Result.bind_ok h
  cases choice with
  | some g =>
    cases done
    exact ⟨all,hit,selected⟩
  | none =>
    have c := covers hit
    have root := c.roots (concrete entry) (by simp)
    obtain ⟨names,_⟩ := lowered done (instances_exact hit).1 fun n m =>
      c.roots (concrete n) (List.mem_map.mpr ⟨n,List.mem_cons_of_mem _ m,rfl⟩)
    simp [←names] at root

theorem reused_entry {p : Checked} (h : p.reachableNamed entry = .ok (graph,[])) :
    ∃ all, p.reachableInstances entry = .ok all ∧ sourceGraph? p all = .ok (some graph) :=
  reuse_of_unnamed ((Surface.RootSelection.singleton_iff p entry).mpr h)

private theorem traversals {p : Checked} (h : p.specializeRoots roots = .ok (graph,named)) :
    p.instancesFrom (roots.map concrete) = .ok (inventory graph named) ∧
    (named.map Prod.snd).Nodup ∧ roots.head?.map (workerName named) = roots.head? ∧ Workers graph (translated named roots) := by
  cases roots with
  | nil =>
    cases h
    exact ⟨Vive.Analysis.Reachable.result_of_scan .finish,by simp,rfl,[],Vive.Analysis.Reachable.result_of_scan .finish,rfl⟩
  | cons entry rest =>
    obtain ⟨_,_,h⟩ := Result.bind_ok h
    obtain ⟨all,hit,h⟩ := Result.bind_ok h
    change p.instancesFrom ((entry::rest).map concrete) = .ok all at hit
    obtain ⟨chosen,ran,done⟩ := Result.bind_ok h
    cases chosen with
    | some g =>
      cases done
      obtain ⟨names,same,r⟩ := reused ran
      refine ⟨by change p.instancesFrom _ = .ok (graph.procs.map localInstance); rw [names]; exact hit,by simp,rfl,?_⟩
      rw [same]
      exact r.workers hit
    | none =>
      have c := covers hit
      have root := c.roots (concrete entry) (by simp)
      obtain ⟨names,numbered,first,workers⟩ := lowered done (instances_exact hit).1 fun n m =>
        c.roots (concrete n) (List.mem_map.mpr ⟨n,List.mem_cons_of_mem _ m,rfl⟩)
      refine ⟨?_,numbered,congrArg some first,workers⟩
      cases named with
      | nil => simp [←names] at root
      | cons q qs =>
        change p.instancesFrom _ = .ok ((q::qs).map Prod.fst)
        rw [names]
        exact hit

/-- The source instances recovered from a native specialization are
    exactly the original search result in its original discovery order. -/
theorem specialized {p : Checked} (h : p.specializeRoots roots = .ok (graph,named)) :
    p.instancesFrom (roots.map concrete) = .ok (inventory graph named) :=
  (traversals h).1

theorem prepared {p : Checked} (h : p.prepareRoots root = .ok (graph,named)) :
    p.instancesFrom [concrete root] = .ok (inventory graph named) := by
  rw [Surface.RootSelection.cached_eq] at h
  exact specialized ((Surface.RootSelection.singleton_iff p root).mpr h)

/-- Facts about both the original instances and the final worker graph. -/
structure Inventory (p : Checked) (roots : List String) (graph : Checked)
    (named : List (ProcInstance × String)) : Prop where
  distinct : (inventory graph named).Nodup
  resolved : Covers p (roots.map concrete) (inventory graph named)
  needed : ∀ i, i ∈ inventory graph named ↔ Needed p (roots.map concrete) i
  count : (inventory graph named).length = if named.isEmpty then graph.procs.length else named.length
  symbols : (named.map Prod.snd).Nodup
  entry : roots.head?.map (workerName named) = roots.head?
  workers : Workers graph (translated named roots)

theorem native {p : Checked} (ran : p.specializeRoots roots = .ok (graph,named)) :
    Inventory p roots graph named := by
  obtain ⟨found,numbered,first,live⟩ := traversals ran
  obtain ⟨distinct,needed⟩ := instances_exact found
  exact ⟨distinct,covers found,needed,(by unfold inventory; split <;> simp),numbered,first,live⟩

/-- The public coverage reader exposes the same source dependency set
    as a native link of this one export. -/
theorem query {p : Checked} (ran : p.prepareRoots root = .ok (graph,named)) :
    Inventory p [root] graph named := by
  rw [Surface.RootSelection.cached_eq] at ran
  exact native ((Surface.RootSelection.singleton_iff p root).mpr ran)

/-- The standalone source entry also names the first specialized worker. -/
theorem query_workers {p : Checked} (ran : p.prepareRoots root = .ok (graph,named)) :
    Workers graph [concrete root] := by
  have iv := query ran
  have name : workerName named root = root := Option.some.inj iv.entry
  simpa [translated,name] using iv.workers

end ViveProofs.Packages.Instances
