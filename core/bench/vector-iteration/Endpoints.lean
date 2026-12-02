import Vive.Core.Compaction
import Vive.Core.CursorBounds
import Vive.Core.CursorVacancy

namespace Vive.Core.VectorEndpoints

open Reference

inductive Side where | front | back

def Side.take (side : Side) (c : Compaction α) :=
  match side with | .front => c.next | .back => c.nextBack

def Side.op : Side → Op
  | .front => .compactNext 0 1
  | .back => .compactNextBack 0 1

private def frame (cap : Nat) (c : Compaction Value) (item : Option Value := none) : Slots :=
  #[some (.compact cap c), item]

private def result (mem : Memory) (cap : Nat) (c : Compaction Value) :
    Option (Value × Compaction Value) → Result Effect
  | none => .ok ⟨false, frame cap c, mem⟩
  | some (x, d) => .ok ⟨true, frame cap d (some x), mem⟩

private def transfer (mem : Memory) (cap : Nat) (c : Compaction Value)
    (taken : Option (Value × Compaction Value)) : Result Effect := do
  let some (x, d) := taken | return ⟨false, frame cap c, mem⟩
  return ⟨true, ((frame cap c).set! 0 (some (.compact cap d))).set! 1 (some x), mem⟩

/-- Both normal edges of the actual Reference operation with a vacant output.
    The allocation, capacity, memory and refusal frame are unchanged. -/
theorem run_endpoint (policy : RunPolicy) (mem : Memory) (cap : Nat)
    (c : Compaction Value) (side : Side) :
    runOp policy (frame cap c) mem side.op = result mem cap c (side.take c) := by
  cases side <;> change transfer mem cap c _ = result mem cap c _ <;> simp only [Side.take]
  · cases h : c.next with
    | none => rfl
    | some pair => rcases pair with ⟨x,d⟩; rfl
  · cases h : c.nextBack with
    | none => rfl
    | some pair => rcases pair with ⟨x,d⟩; rfl

private def Side.before (s : Side) (front : List α) (x : α) :=
  match s with | .front => front ++ [x] | .back => front
private def Side.after (s : Side) (rear : List α) (x : α) :=
  match s with | .front => rear | .back => x :: rear

/-- Both lists are in original vector order. Each move records the item
    observed by the caller, including in arbitrary interleavings. -/
inductive Walk (initial : List α) : List α → Compaction α → Nat → List α → Prop where
  | start : Walk initial [] ⟨#[], 0, initial⟩ initial.length []
  | move {front : List α} {c : Compaction α} {left : Nat} {rear : List α} {side : Side} {x : α} {d : Compaction α} :
      Walk initial front c left rear → side.take c = some (x, d) →
      Walk initial (side.before front x) d (left - 1) (side.after rear x)
  | empty {front : List α} {c : Compaction α} {left : Nat} {rear : List α} {side : Side} :
      Walk initial front c left rear → side.take c = none →
      Walk initial front c left rear

theorem walk_interval (hist : Walk initial front c left rear) :
    front ++ c.unread ++ rear = initial ∧ c.kept = #[] ∧
    c.holes = front.length ∧ c.unread.length = left := by
  induction hist with
  | start => simp
  | empty _ _ ih => exact ih
  | @move front c left rear side x d _ taken ih =>
    obtain ⟨order, kept, holes, len⟩ := ih
    obtain ⟨ks, gap, unread, rfl⟩ := c.as_mk
    cases side with
    | front =>
      cases unread with
      | nil => simp [Side.take, Compaction.next] at taken
      | cons y ys =>
        simp [Side.take, Compaction.next] at taken
        obtain ⟨rfl, rfl⟩ := taken
        simp_all [Side.before, Side.after, List.append_assoc] <;> omega
    | back =>
      cases last : unread.getLast? with
      | none =>
        have empty := List.getLast?_eq_none_iff.mp last
        subst unread
        simp [Side.take, Compaction.nextBack] at taken
      | some y =>
        obtain ⟨xs,rfl⟩ := List.getLast?_eq_some_iff.mp last
        rw [Side.take, Compaction.nextBack_append] at taken
        cases taken
        simp_all [Side.before, Side.after, List.append_assoc] <;> omega

theorem refused_iff_empty (side : Side) (c : Compaction α) :
    side.take c = none ↔ c.unread = [] := by
  obtain ⟨kept,holes,unread,rfl⟩ := c.as_mk
  cases side with
  | front => cases unread <;> simp [Side.take, Compaction.next]
  | back =>
    cases last : unread.getLast? with
    | none =>
      have empty := List.getLast?_eq_none_iff.mp last
      simp [Side.take, Compaction.nextBack, last, empty]
    | some x =>
      obtain ⟨xs,rfl⟩ := List.getLast?_eq_some_iff.mp last
      simp [Side.take, Compaction.nextBack_append]

/-- Exactly one word decrement is representable on every accepted step. -/
theorem word_remaining {side : Side} (hist : Walk initial front c left rear)
    (taken : side.take c = some (x,d)) (counter : UInt64) (h : counter.toNat = left) :
    (counter - 1).toNat = d.unread.length := by
  have len := (walk_interval hist).2.2.2
  have pos : c.unread ≠ [] := by
    intro e
    rw [(refused_iff_empty side c).2 e] at taken
    contradiction
  have nz : 0 < c.unread.length := List.length_pos_iff.mpr pos
  have safe : (1 : UInt64) ≤ counter := UInt64.le_iff_toNat_le.mpr (by simpa [h, ← len] using nz)
  rw [UInt64.toNat_sub_of_le _ _ safe, h]
  simpa using (walk_interval (Walk.move hist taken)).2.2.2.symm

/-- Earlier forward bound and vacancy observations cannot certify the rear
    guard or survive a rear step as facts about a later front step. -/
theorem rear_forgets (cfg : CursorBounds.Config) (ok : Bool) (cursor dst cap tracked lower : Nat) :
    cfg.event ok (.compactNextBack cursor dst) = .forget ∧
    CursorVacancy.effect cap tracked ok (.compactNextBack cursor dst) lower =
      some (if cursor = tracked ∨ dst = tracked then 0 else lower) := by
  refine ⟨by cases ok <;> rfl, ?_⟩
  by_cases a : cursor = tracked <;> by_cases b : dst = tracked <;>
    simp [CursorVacancy.effect,CursorVacancy.carry,CallFrame.keeps,Range.writtenSlots,
      ScalarInputs.primitiveKeeps,ScalarInputs.written,SlotUse.disjoint,
      Operation.foldOperands,Operation.traverse,a,b]

end Vive.Core.VectorEndpoints

