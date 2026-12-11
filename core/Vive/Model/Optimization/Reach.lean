import Std.Data.HashSet.Lemmas
import Vive.Model.Optimization.Access
import Vive.Model.Optimization.LiveBlocks
import Vive.Model.Optimization.SavedWords

namespace Vive.Model.Optimization.Reach

open Vive.Analysis

open Language

/-- Keep original procedure and PC indices. The same optimized instructions
    drive traversal, library selection and rendering. -/
structure Procedure where
  id : Nat
  source : Proc Standard.Ctx Standard.Op Standard.Cut
  code : Array (Option Constants.Statement)
  bounded : Array Bool

def compileProcedure (id : Nat) (f : Proc Standard.Ctx Standard.Op Standard.Cut) : Procedure :=
  let code := Constants.optimize f
  let (bounded, prepared) := Access.prepare f (code.map fun stmt => stmt.map (SavedWords.rewrite code))
  ⟨id, f, prune prepared, bounded⟩

def callees : Constants.Statement → List Nat
  | .call _ id .. | .tail id => [id]
  | .fork _ left right .. => [left, right]
  | _ => []

def Procedure.targets (p : Procedure) : List Nat :=
  p.code.toList.flatMap fun stmt => stmt.elim [] callees

def Procedure.ops (p : Procedure) : List Standard.Op :=
  p.code.toList.filterMap fun stmt => match stmt with
    | some (.prim op ..) => some op | _ => none

private structure Queue where
  known : _root_.Std.HashSet Nat
  todo : List Nat

private def enqueue (q : Queue) : List Nat → Queue
  | [] => q
  | i :: more =>
    if i ∈ q.known then enqueue q more else enqueue ⟨q.known.insert i, i :: q.todo⟩ more

/-- The lookup key is the program's procedure ID. A lowering step rewrites its
    body at that ID; references in the body still use original procedure IDs. -/
private def visit (byId : Nat → Option Procedure) :
    Nat → Queue → List Procedure → Except String (List Procedure)
  | _, ⟨_, []⟩, done => .ok done
  | 0, _, _ => .error "reachable procedures exceed the program size"
  | n + 1, ⟨known, id :: rest⟩, done =>
    match byId id with
    | none => .error s!"unknown procedure {id}"
    | some body =>
      let p := {body with id := id}
      visit byId n (enqueue ⟨known, rest⟩ p.targets) (p :: done)

/-- Each ID is enqueued once, including recursive and mutually recursive
    procedures. Sorting restores source order for native layout. -/
private def fromLookup (size entry : Nat) (byId : Nat → Option Procedure) :
    Except String (List Procedure) := do
  let kept ← visit byId size ⟨{entry}, [entry]⟩ []
  return kept.mergeSort (fun a b => a.id ≤ b.id)

def plan (program : Program Standard.Ctx Standard.Op Standard.Cut) (entry : Nat) :
    Except String (List Procedure) :=
  let table := program.toArray
  fromLookup table.size entry fun id => table[id]?.map (compileProcedure id)

/-- Re-close an existing plan after lowering with information available only
    after the first traversal. Only reached bodies are transformed. -/
def refine (size entry : Nat) (prepared : List Procedure) (transform : Procedure → Procedure) :
    Except String (List Procedure) :=
  let table : _root_.Std.HashMap Nat Procedure :=
    prepared.foldl (fun byId p => byId.insert p.id p) {}
  fromLookup size entry fun id => (table.get? id).map transform

private def Covered (done : List Procedure) (q : Queue) (i : Nat) :=
  i ∈ done.map Procedure.id ∨ i ∈ q.todo

private def Accounted (done : List Procedure) (q : Queue) :=
  ∀ i ∈ q.known, Covered done q i

private theorem enqueue_spec {done : List Procedure} (known : Accounted done q) (refs : List Nat) :
    Accounted done (enqueue q refs) ∧
    (∀ i, Covered done q i → Covered done (enqueue q refs) i) ∧
    ∀ i ∈ refs, Covered done (enqueue q refs) i := by
  induction refs generalizing q with
  | nil => exact ⟨known, fun _ h => h, by simp⟩
  | cons i refs ih =>
    rw [enqueue]
    split
    · rename_i present
      obtain ⟨all, kept, new⟩ := ih known
      exact ⟨all, kept, fun j hj => (List.mem_cons.mp hj).elim
        (fun e => e ▸ kept i (known i present)) (fun h => new j h)⟩
    · let next : Queue := ⟨q.known.insert i, i :: q.todo⟩
      have carry : ∀ j, Covered done q j → Covered done next j := fun j h =>
        h.elim Or.inl (fun h => Or.inr (List.mem_cons_of_mem _ h))
      have fresh : Covered done next i := Or.inr (List.mem_cons_self ..)
      have nextKnown : Accounted done next := by
        intro j hj
        rcases _root_.Std.HashSet.mem_insert.mp hj with eq | old
        · exact (eq_of_beq eq) ▸ fresh
        · exact carry j (known j old)
      obtain ⟨all, kept, new⟩ := ih nextKnown
      exact ⟨all, fun j h => kept j (carry j h), fun j hj => (List.mem_cons.mp hj).elim
        (fun e => by subst j; exact kept i fresh) (fun h => new j h)⟩

private def Closed (kept : List Procedure) :=
  ∀ p ∈ kept, ∀ id ∈ p.targets, id ∈ kept.map Procedure.id

private theorem visit_closed {byId q done kept n}
    (known : Accounted done q)
    (expanded : ∀ p ∈ done, ∀ id ∈ p.targets, Covered done q id)
    (finished : visit byId n q done = .ok kept) :
    (∀ id, Covered done q id → id ∈ kept.map Procedure.id) ∧ Closed kept := by
  induction n generalizing q done with
  | zero =>
    rcases q with ⟨seen, todo⟩
    cases todo <;> simp only [visit, Except.ok.injEq] at finished
    · subst kept
      exact ⟨fun _ h => h.elim _root_.id (by simp),
        fun p h i ref => (expanded p h i ref).elim _root_.id (by simp)⟩
    · contradiction
  | succ n ih =>
    rcases q with ⟨seen, todo⟩
    cases todo with
    | nil =>
      simp only [visit, Except.ok.injEq] at finished
      subst kept
      exact ⟨fun _ h => h.elim _root_.id (by simp),
        fun p h i ref => (expanded p h i ref).elim _root_.id (by simp)⟩
    | cons id rest =>
      simp only [visit] at finished
      split at finished
      · contradiction
      · rename_i body found
        let p := {body with id := id}
        let next : Queue := ⟨seen, rest⟩
        have pop : ∀ i, Covered done ⟨seen, id :: rest⟩ i → Covered (p :: done) next i := by
          intro i h
          rcases h with h | h
          · exact Or.inl (List.mem_cons_of_mem _ h)
          · rcases List.mem_cons.mp h with rfl | h
            · exact Or.inl (List.mem_cons_self ..)
            · exact Or.inr h
        obtain ⟨accounted, carry, refs⟩ := enqueue_spec (done := p :: done)
          (q := next) (fun i h => pop i (known i h)) p.targets
        have scanned : ∀ v ∈ p :: done, ∀ i ∈ v.targets,
            Covered (p :: done) (enqueue next p.targets) i := by
          intro v hv i h
          rcases List.mem_cons.mp hv with rfl | h'
          · exact refs i h
          · exact carry i (pop i (expanded v h' i h))
        obtain ⟨covers, closed⟩ := ih accounted scanned finished
        exact ⟨fun i h => covers i (carry i (pop i h)), closed⟩

private theorem fromLookup_closed {size entry byId kept}
    (accepted : fromLookup size entry byId = .ok kept) :
    entry ∈ kept.map Procedure.id ∧ Closed kept := by
  unfold fromLookup at accepted
  cases done : visit byId size ⟨{entry}, [entry]⟩ [] with
  | error => rw [done] at accepted; contradiction
  | ok result =>
    rw [done] at accepted
    change Except.ok (result.mergeSort (fun a b => decide (a.id ≤ b.id))) = Except.ok kept at accepted
    injection accepted with accepted
    subst kept
    obtain ⟨root, closed⟩ := visit_closed
      (fun i h => Or.inr (by
        have same : entry = i := by simpa using h
        simp [same]))
      (fun p h => by cases h) done
    have sorted (i : Nat) : i ∈ (result.mergeSort (fun a b => decide (a.id ≤ b.id))).map Procedure.id ↔
        i ∈ result.map Procedure.id := by simp only [List.mem_map, List.mem_mergeSort]
    exact ⟨(sorted _).mpr (root _ (Or.inr (by simp))),
      fun p h i ref => (sorted _).mpr (closed p (List.mem_mergeSort.mp h) i ref)⟩

/-- Every target named by a retained call, tail or fork has a definition.
    Which basic blocks can execute is decided by the preceding constant pass. -/
theorem plan_closed {program entry kept} (accepted : plan program entry = .ok kept) :
    entry ∈ kept.map Procedure.id ∧
    ∀ p ∈ kept, ∀ id ∈ p.targets, id ∈ kept.map Procedure.id :=
  fromLookup_closed accepted

/-- Closure is checked against the transformed instructions returned to the renderer. -/
theorem refine_closed {size entry prepared transform kept}
    (accepted : refine size entry prepared transform = .ok kept) :
    entry ∈ kept.map Procedure.id ∧
    ∀ p ∈ kept, ∀ id ∈ p.targets, id ∈ kept.map Procedure.id :=
  fromLookup_closed accepted

end Vive.Model.Optimization.Reach
