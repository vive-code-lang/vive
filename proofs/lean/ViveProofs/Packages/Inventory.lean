-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Packages.Instances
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

private theorem found_name {p : Checked} (h : p.procedure n = .ok q) : q.decl.name = n := by
  unfold Checked.procedure at h
  cases eq : p.findProc? n <;> simp only [eq,Option.elim_some,Option.elim_none,Except.ok.injEq,reduceCtorEq] at h
  subst q
  rw [Checked.findProc?_eq] at eq
  simpa using List.find?_some eq

private abbrev Reuse := MProd (Option (Option Checked)) (List CheckedProc)
private def read (p : Checked) (i : ProcInstance) (s : Reuse) : Result (ForInStep Reuse) := do
  if !i.types.isEmpty then return .done ⟨some none,s.snd⟩
  let q ← p.procedure i.name
  if reusableBody p q then return .yield ⟨none,q::s.snd⟩
  else return .done ⟨some none,s.snd⟩

private theorem identified (all : List ProcInstance)
    (h : forIn all ⟨none,rev⟩ (read p) = .ok s) :
    s.fst = some none ∨ s.fst = none ∧
      s.snd.reverse.map localInstance = rev.reverse.map localInstance ++ all := by
  induction all generalizing rev with
  | nil => cases h; simp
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
        have name := found_name found
        have same : localInstance q = i := by
          cases i; simp_all [localInstance,concrete]
        simpa [same,List.append_assoc] using ih (rev := q::rev) done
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
    graph.procs.map localInstance = all := by
  obtain ⟨r,scan,rest⟩ := Result.bind_ok h
  change forIn all ⟨none,[]⟩ (read p) = .ok r at scan
  rcases identified all scan with stop | ⟨next,eq⟩
  · simp only [stop] at rest
    cases rest
  simp only [next, pure_bind] at rest
  obtain ⟨u,check,done⟩ := Result.bind_ok rest
  change forIn r.snd.reverse ⟨none,()⟩ inspect = .ok u at check
  rcases status _ check with stop | next
  · simp only [stop] at done
    cases done
  · simp only [next, pure_bind] at done
    cases done; exact eq

private theorem erase_names (all : List ProcInstance) (symbol : Nat → ProcInstance → String) :
    (all.mapIdx (fun n i => (i,symbol n i))).map Prod.fst = all := by
  apply List.ext_getElem <;> simp

private theorem original_instances (h : ConcreteImage.build p entry all rs = .ok image) :
    image.named.map Prod.fst = all := by
  obtain ⟨_,_,rest⟩ := Result.bind_ok h
  obtain ⟨_,_,done⟩ := Result.bind_ok rest
  cases done
  exact erase_names all _

private theorem lower_names (h : KeyLower.lowerInstances p entry all false others = .ok (graph,named)) :
    named.map Prod.fst = all := by
  have same : Result.Ensures (fun pair => pair.2.map Prod.fst = all)
      (KeyLower.lowerInstances p entry all false others) := by
    unfold KeyLower.lowerInstances
    simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, pure_bind, Result.ensures_bind]
    intro rs _ image made
    have names := original_instances made
    repeat' first
      | exact names
      | intro _
      | simp only [Result.ensures_bind,Result.ensures_pure,Result.ensures_throw,pure_bind]
      | split
  unfold Result.Ensures at same
  exact same _ h

/-- The source instances recovered from a native specialization are
    exactly the original search result in its original discovery order. -/
theorem specialized {p : Checked} (h : p.specializeRoots roots = .ok (graph,named)) :
    p.instancesFrom (roots.map concrete) = .ok (inventory graph named) := by
  cases roots with
  | nil =>
    cases h
    exact Vive.Analysis.Reachable.result_of_scan .finish
  | cons entry rest =>
    obtain ⟨_,_,h⟩ := Result.bind_ok h
    obtain ⟨all,hit,h⟩ := Result.bind_ok h
    obtain ⟨chosen,ran,done⟩ := Result.bind_ok h
    cases chosen with
    | some g =>
      cases done
      change p.instancesFrom _ = .ok (graph.procs.map localInstance)
      rw [reused ran]
      exact hit
    | none =>
      have names := lower_names done
      have first := (covers hit).roots (concrete entry) (by simp [concrete])
      cases named with
      | nil => simp [←names] at first
      | cons q qs =>
        change p.instancesFrom _ = .ok ((q::qs).map Prod.fst)
        rw [names]
        exact hit

theorem prepared {p : Checked} (h : p.prepareRoots root = .ok (graph,named)) :
    p.instancesFrom [concrete root] = .ok (inventory graph named) := by
  rw [Surface.RootSelection.cached_eq] at h
  exact specialized ((Surface.RootSelection.singleton_iff p root).mpr h)

/-- Membership, closure and the count reported for the source inventory. -/
structure Inventory (p : Checked) (roots : List String) (graph : Checked)
    (named : List (ProcInstance × String)) : Prop where
  distinct : (inventory graph named).Nodup
  resolved : Covers p (roots.map concrete) (inventory graph named)
  needed : ∀ i, i ∈ inventory graph named ↔ Needed p (roots.map concrete) i
  count : (inventory graph named).length = if named.isEmpty then graph.procs.length else named.length

theorem native {p : Checked} (ran : p.specializeRoots roots = .ok (graph,named)) :
    Inventory p roots graph named := by
  have found := specialized ran
  obtain ⟨distinct,needed⟩ := instances_exact found
  exact ⟨distinct,covers found,needed,by unfold inventory; split <;> simp⟩

/-- The public coverage reader exposes the same source dependency set
    as a native link of this one export. -/
theorem query {p : Checked} (ran : p.prepareRoots root = .ok (graph,named)) :
    Inventory p [root] graph named := by
  rw [Surface.RootSelection.cached_eq] at ran
  exact native ((Surface.RootSelection.singleton_iff p root).mpr ran)

end ViveProofs.Packages.Instances
