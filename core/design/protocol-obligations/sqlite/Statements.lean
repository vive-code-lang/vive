import Std

/-! Model the library that retains the acquired connection in its checked
aggregate. A provider's issuance relation is an explicit parameter. Recovering
the original connection and counting outstanding statements do not depend on
that relation being truthful. -/
namespace Statements

inductive State (Db Stmt : Type) where
  | database (db : Db)
  | queries (db : Db) (top : Stmt) (outer : List Stmt)
  | closed

inductive Event (Stmt : Type) where
  | prepare (s : Stmt)
  | finalize (s : Stmt) (ok : Bool)
  | other
  | close

variable {Db Stmt : Type} (issue : Db → Stmt → Prop)

inductive Step : State Db Stmt → Event Stmt → State Db Stmt → Prop where
  | first (issued : issue db s) : Step (.database db) (.prepare s) (.queries db s [])
  | push (issued : issue db s) (fresh : s ∉ top :: tail) :
      Step (.queries db top tail) (.prepare s) (.queries db s (top :: tail))
  | keep : Step state .other state
  | swap : Step (.queries db s (t :: tail)) .other (.queries db t (s :: tail))
  | pop : Step (.queries db s (t :: tail)) (.finalize s ok) (.queries db t tail)
  | finish : Step (.queries db s []) (.finalize s ok) (.database db)
  | close : Step (.database db) .close .closed

inductive Trace : State Db Stmt → List (Event Stmt) → State Db Stmt → Prop where
  | nil : Trace state [] state
  | cons (head : Step issue a e b) (tail : Trace b rest c) : Trace a (e :: rest) c

def live : State Db Stmt → List Stmt
  | .queries _ top tail => top :: tail
  | _ => []

def Retains (db : Db) : State Db Stmt → Prop
  | .database held | .queries held .. => held = db
  | .closed => True

theorem retained_step (h : Step issue before event after) (held : Retains db before) :
    Retains db after := by
  cases h <;> first | exact held | trivial

def change [DecidableEq Stmt] (s : Stmt) : Event Stmt → Int
  | .prepare t => if t = s then 1 else 0
  | .finalize t _ => if t = s then -1 else 0
  | _ => 0

theorem count_step [DecidableEq Stmt] (h : Step issue before event after) (s : Stmt) :
    ((live after).count s : Int) = ((live before).count s : Int) + change s event := by
  cases h <;> simp only [live, change, List.count_cons, List.count_nil, beq_iff_eq] <;>
    (repeat' split) <;> simp_all <;> omega

/-- With any provider, the recovered connection is the acquired one. Each
live occurrence represents a prepare that has not yet been finalized. -/
theorem trace_custody [DecidableEq Stmt] (trace : Trace issue before events after)
    (held : Retains db before) : Retains db after ∧ ∀ s, ((live after).count s : Int) =
      ((live before).count s : Int) + (events.map (change s)).sum := by
  induction trace with
  | nil => exact ⟨held, by simp⟩
  | cons head _ ih =>
    obtain ⟨last, counts⟩ := ih (retained_step issue head held)
    refine ⟨last, fun s => ?_⟩
    rw [counts, count_step issue head]
    simp [Int.add_assoc]

theorem close_settled [DecidableEq Stmt] (trace : Trace issue (.database db) events before)
    (closing : Step issue before .close after) :
    before = .database db ∧ ∀ s, (events.map (change s)).sum = 0 := by
  cases closing
  obtain ⟨held, counts⟩ := trace_custody issue trace (db := db) rfl
  exact ⟨by rw [show _ = db from held], fun s => by simpa [live] using (counts s).symm⟩

variable (parent : Stmt → Db)

/-- Correct attribution of each statement additionally needs prepare to use
its supplied database. The client never asks a statement to restore its parent. -/
theorem trace_origins (sound : ∀ {d s}, issue d s → parent s = d)
    (trace : Trace issue before events after) (held : Retains db before)
    (owned : ∀ s ∈ live before, parent s = db) : ∀ s ∈ live after, parent s = db := by
  induction trace with
  | nil => exact owned
  | cons head _ ih =>
    apply ih (retained_step issue head held)
    cases head with
    | first issued => simpa [live] using (sound issued).trans held
    | push issued _ =>
      intro item member
      rcases List.mem_cons.mp member with same | older
      · subst item
        exact (sound issued).trans held
      · exact owned _ older
    | keep => exact owned
    | swap =>
      intro item member
      exact owned _ (by simpa only [live, List.mem_cons, or_left_comm] using member)
    | pop => exact fun item member => owned item (List.mem_cons_of_mem _ member)
    | finish => simp [live]
    | close => simp [live]

end Statements
