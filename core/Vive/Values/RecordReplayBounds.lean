import Vive.Values.Optimize.RecordReplay

namespace Vive.Values.RecordReplay

private abbrev Words := Nat → UInt64
private def agree (needed : List Nat) (left right : Words) :=
  ∀ i ∈ needed, left i = right i

/-- On a fitted row every recorded assignment has a deterministic value from
    its word inputs and the fixed immutable view. Instructions with the same
    registers can still compute different values, so the evaluator takes the PC. -/
private def assign (w : Write) (eval : Nat → List UInt64 → UInt64) (slots : Words) : Words :=
  fun i => if i = w.dst then eval w.pc (w.reads.map slots) else slots i

private def run (eval : Nat → List UInt64 → UInt64) : List Write → Words → Words
  | [], slots => slots
  | w :: rest, slots => assign w eval (run eval rest slots)

private theorem step_agrees (w : Write) (eval) (live : List Nat) (a b : Words)
    (h : agree (w.before live) a b) : agree live (assign w eval a) (assign w eval b) := by
  intro i member
  by_cases need : w.dst ∈ live
  · by_cases dst : i = w.dst
    · have same : w.reads.map a = w.reads.map b := by
        apply List.map_congr_left
        intro k read
        exact h k (by simp [Write.before,need,mem_beforeWrite,read])
      simp [assign,dst,same]
    · have old := h i (by simp [Write.before,need,mem_beforeWrite,member,dst])
      simp [assign,dst,old]
  · have dst : i ≠ w.dst := fun e => need (e ▸ member)
    have old := h i (by simp [Write.before,need,member])
    simp [assign,dst,old]

private theorem run_agrees (writes : List Write) (eval) (a b : Words) (live : List Nat)
    (h : agree (inputs writes live) a b) : agree live (run eval writes a) (run eval writes b) := by
  induction writes generalizing live with
  | nil => exact h
  | cons w rest ih => exact step_agrees w eval live _ _ (ih (w.before live) h)

private theorem unchanged (writes : List Write) (eval) (slots : Words) (i : Nat)
    (outside : i ∉ writes.map Write.dst) : run eval writes slots i = slots i := by
  induction writes with
  | nil => rfl
  | cons w rest ih =>
    simp only [List.map_cons,List.mem_cons,not_or] at outside
    simpa [run,assign,outside.1] using ih outside.2

/-- A full row restores the entire word state, even if replay starts with
    unrelated values in slots written by previous rows. -/
theorem replay_agrees (writes : List Write) (cursor : Nat) (selected : replayable writes cursor = true)
    (eval : Nat → List UInt64 → UInt64) (early replay : Words) (position : early cursor = replay cursor)
    (stable : ∀ i, i ∉ writes.map Write.dst → early i = replay i) :
    run eval writes early = run eval writes replay := by
  have needed : agree (inputs writes (writes.map Write.dst)) early replay := by
    intro i member
    have selectedInputs := List.all_eq_true.mp selected i member
    by_cases same : i = cursor
    · simpa [same] using position
    · apply stable
      intro changed
      simp [same,changed] at selectedInputs
  have restored := run_agrees writes eval early replay _ needed
  funext i
  by_cases changed : i ∈ writes.map Write.dst
  · exact restored i changed
  · rw [unchanged writes eval early i changed,unchanged writes eval replay i changed]
    exact stable i changed

end Vive.Values.RecordReplay
