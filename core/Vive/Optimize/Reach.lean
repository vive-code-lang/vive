import Vive.Optimize.Constants
import Vive.Optimize.SavedWords

namespace Vive.Optimize.Reach

open Language

/-- Keep original procedure and PC indices. The same optimized instructions
    drive traversal, library selection and rendering. -/
structure Procedure where
  id : Nat
  source : Proc Standard.Ctx Standard.Op Standard.Cut
  code : Array (Option Constants.Statement)

private def compileProcedure (id : Nat) (f : Proc Standard.Ctx Standard.Op Standard.Cut) : Procedure :=
  let code := Constants.optimize f
  ⟨id, f, code.map fun stmt => stmt.map (SavedWords.rewrite code)⟩

private def callees : Constants.Statement → List Nat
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

private def visit (program : Array (Proc Standard.Ctx Standard.Op Standard.Cut)) :
    Nat → Queue → List Procedure → Except String (List Procedure)
  | _, ⟨_, []⟩, done => .ok done
  | 0, _, _ => .error "reachable procedures exceed the program size"
  | n + 1, ⟨known, id :: rest⟩, done =>
    match program[id]? with
    | none => .error s!"unknown procedure {id}"
    | some f =>
      let p := compileProcedure id f
      visit program n (enqueue ⟨known, rest⟩ p.targets) (p :: done)

/-- Each ID is enqueued once, including recursive and mutually recursive
    procedures. Sorting restores source order for native layout. -/
def plan (program : Program Standard.Ctx Standard.Op Standard.Cut) (entry : Nat) :
    Except String (List Procedure) := do
  let table := program.toArray
  let kept ← visit table table.size ⟨{entry}, [entry]⟩ []
  return kept.mergeSort (fun a b => a.id ≤ b.id)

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

private theorem visit_closed {program q done kept n}
    (known : Accounted done q)
    (expanded : ∀ p ∈ done, ∀ id ∈ p.targets, Covered done q id)
    (finished : visit program n q done = .ok kept) :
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
      · rename_i f lookup
        let p := compileProcedure id f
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

/-- Every target named by a retained call, tail or fork has a definition.
    Which basic blocks can execute is decided by the preceding constant pass. -/
theorem plan_closed {program entry kept} (accepted : plan program entry = .ok kept) :
    entry ∈ kept.map Procedure.id ∧
    ∀ p ∈ kept, ∀ id ∈ p.targets, id ∈ kept.map Procedure.id := by
  unfold plan at accepted
  dsimp only at accepted
  cases done : visit program.toArray program.toArray.size ⟨{entry}, [entry]⟩ [] with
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

end Vive.Optimize.Reach
