-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Scope.Pending

namespace ViveProofs.Scheduling.Scope
open Vive.Surface

open Vive.Surface.Elaboration ViveProofs.Parser

variable {α : Type} {action : α → Solve Bool}

/-- Each lexical arm starts with the entering obligations. A continuing
    arm reconciles its own remaining names with the earlier continuing
    arms. A transferring arm leaves their common set alone. -/
inductive Consulted (action : α → Solve Bool) (before : Pending) :
    List α → Option Pending → Problem → Option Pending → Problem → Prop where
  | nil : Consulted action before [] prior s prior s
  | transfer (arm : Reads (nested (action x)) {s with pending := before} true t)
      (rest : Consulted action before xs prior t out last) :
      Consulted action before (x :: xs) prior s out last
  | next (arm : Reads (nested (action x)) {s with pending := before} false t)
      (same : ∀ p, prior = some p → Same p t.pending)
      (rest : Consulted action before xs (some t.pending) t out last) :
      Consulted action before (x :: xs) prior s out last

private def collect (site : Site) (action : α → Solve Bool) (before : Pending)
    (x : α) (prior : Option Pending) : Solve (ForInStep (Option Pending)) := do
  modify fun s => {s with pending := before}
  if ← nested (action x) then return .yield prior
  if let some p := prior then samePending site p
  return .yield (some (← get).pending)

private theorem consulted_loop {arms : List α} (ok : Reads (forIn arms prior (collect site action before)) s out t) :
    Consulted action before arms prior s out t := by
  induction arms generalizing s prior with
  | nil =>
    rw [List.forIn_nil,reads_pure] at ok
    obtain ⟨rfl,rfl⟩ := ok
    exact .nil
  | cons x xs ih =>
    rw [List.forIn_cons,reads_bind] at ok
    obtain ⟨step,after,one,rest⟩ := ok
    simp [collect,reads_ite,and_assoc,-Bool.exists_bool] at one
    obtain ⟨flag,u,read,more⟩ := one
    cases flag with
    | true =>
      simp at more
      obtain ⟨rfl,rfl⟩ := more
      exact .transfer read (ih rest)
    | false =>
      cases prior <;> simp [samePending_iff,and_assoc] at more
      · obtain ⟨rfl,rfl⟩ := more
        exact .next read (by simp) (ih rest)
      · obtain ⟨same,rfl,rfl⟩ := more
        exact .next read (by simpa using same) (ih rest)

theorem consulted (ok : Reads (branches site arms action) s flag t) :
    ∃ retained last, Consulted action s.pending arms.toList none s retained last ∧
      flag = retained.isNone ∧ t = {last with pending := retained.getD {}} := by
  unfold branches at ok
  simp only [reads_bind,reads_get,modified,reads_pure] at ok
  obtain ⟨_,_,⟨rfl,rfl⟩,pending,last,gather,_,_,merged,rfl,rfl⟩ := ok
  refine ⟨pending,last,?_,rfl,?_⟩
  · apply consulted_loop (site := site)
    rw [Array.forIn_toList]
    exact gather
  · cases merged; rfl

theorem Consulted.retains (h : Consulted action before arms prior s final t) (held : prior = some p) :
    ∃ q, final = some q ∧ Same p q := by
  induction h generalizing p with
  | nil => exact ⟨p,held,fun _ => Iff.rfl⟩
  | transfer _ _ ih => exact ih held
  | next _ same _ ih =>
    obtain ⟨q,done,eq⟩ := ih rfl
    exact ⟨q,done,fun name => (same _ held name).trans (eq name)⟩

private theorem opened (ok : Reads (nested (action x)) s flag t) :
    ∃ u, Reads (action x) {s with scope := {}} flag u ∧ u.pending = t.pending := by
  simp [nested,and_assoc,-Bool.exists_bool] at ok
  obtain ⟨_,u,ran,rfl,rfl⟩ := ok
  exact ⟨u,ran,rfl⟩

theorem Consulted.arm (h : Consulted action before arms prior s final t) (has : x ∈ arms) :
    ∃ a done b, a.pending = before ∧ Reads (action x) a done b ∧
      (done = false → ∃ q, final = some q ∧ Same b.pending q) := by
  induction h with
  | nil => cases has
  | transfer entered _ ih =>
    rcases List.mem_cons.mp has with rfl | rest
    · obtain ⟨_,ran,eq⟩ := opened entered
      exact ⟨_,true,_,rfl,ran,by simp⟩
    · exact ih rest
  | next entered _ tail ih =>
    rcases List.mem_cons.mp has with rfl | rest
    · obtain ⟨_,ran,eq⟩ := opened entered
      refine ⟨_,false,_,rfl,ran,fun _ => ?_⟩
      rw [eq]
      exact tail.retains rfl
    · exact ih rest

/-- Every arm of a checked branch is examined starting with the
    incoming live names. Every continuing arm has exactly the names
    carried into the following statement. -/
theorem branch_arm (ok : Reads (branches site arms action) s flag t) (has : x ∈ arms) :
    ∃ a done b, a.pending = s.pending ∧ Reads (action x) a done b ∧
      (done = false → flag = false ∧ Same b.pending t.pending) := by
  obtain ⟨pending,last,trace,rfl,rfl⟩ := consulted ok
  obtain ⟨a,done,b,first,ran,next⟩ := trace.arm (Array.mem_toList_iff.mpr has)
  refine ⟨a,done,b,first,ran,fun resumed => ?_⟩
  obtain ⟨q,rfl,same⟩ := next resumed
  exact ⟨rfl,same⟩

end ViveProofs.Scheduling.Scope
