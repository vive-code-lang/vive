import Std

/-! The public SQLite operations as transitions. The only provider law used to
identify the owner is that preparing a statement on a database makes that
database its parent. Neither a runtime brand nor a retained close counter
appears in the library's representation. -/
namespace Statements

inductive State (Db Stmt : Type) where
  | database (db : Db)
  | queries (top : Stmt) (outer : List Stmt)
  | closed

inductive Event (Stmt : Type) where
  | prepare (s : Stmt)
  | finalize (s : Stmt) (ok : Bool)
  | other
  | close

variable {Db Stmt : Type} (parent : Stmt → Db)

inductive Step : State Db Stmt → Event Stmt → State Db Stmt → Prop where
  | first (issued : parent s = db) : Step (.database db) (.prepare s) (.queries s [])
  | push (issued : parent s = parent top) (fresh : s ∉ top :: tail) :
      Step (.queries top tail) (.prepare s) (.queries s (top :: tail))
  | keep : Step state .other state
  | swap : Step (.queries s (t :: tail)) .other (.queries t (s :: tail))
  | pop : Step (.queries s (t :: tail)) (.finalize s ok) (.queries t tail)
  | finish : Step (.queries s []) (.finalize s ok) (.database (parent s))
  | close : Step (.database db) .close .closed

def live : State Db Stmt → List Stmt
  | .queries top tail => top :: tail
  | _ => []

def Owns (db : Db) : State Db Stmt → Prop
  | .database held => held = db
  | .queries top tail => ∀ s ∈ top :: tail, parent s = db
  | .closed => True

theorem owns_step (h : Step parent before event after) (owns : Owns parent db before) :
    Owns parent db after := by
  cases h with
  | first issued => simpa [Owns] using issued.trans owns
  | push issued _ =>
    intro item member
    rcases List.mem_cons.mp member with same | older
    · subst item
      exact issued.trans (owns _ (List.mem_cons_self ..))
    · exact owns _ older
  | keep => exact owns
  | swap =>
    intro item member
    exact owns _ (by simpa only [List.mem_cons, or_left_comm] using member)
  | pop => exact fun item member => owns item (List.mem_cons_of_mem _ member)
  | finish => exact owns _ (List.mem_cons_self ..)
  | close => trivial

variable [DecidableEq Stmt]

def change (s : Stmt) : Event Stmt → Int
  | .prepare t => if t = s then 1 else 0
  | .finalize t _ => if t = s then -1 else 0
  | _ => 0

theorem count_step (h : Step parent before event after) (s : Stmt) :
    ((live after).count s : Int) = ((live before).count s : Int) + change s event := by
  cases h <;> simp only [live, change, List.count_cons, List.count_nil, beq_iff_eq] <;>
    (repeat' split) <;> simp_all <;> omega

inductive Trace : State Db Stmt → List (Event Stmt) → State Db Stmt → Prop where
  | nil : Trace state [] state
  | cons (head : Step parent a e b) (tail : Trace b rest c) : Trace a (e :: rest) c

/-- Every finite client trace preserves the originating connection. Across any
prefix the number of live occurrences of each statement is exactly the number
prepared minus the number finalized, including finalize errors. -/
theorem trace_custody (trace : Trace parent before events after) (owns : Owns parent db before) :
    Owns parent db after ∧ ∀ s, ((live after).count s : Int) =
      ((live before).count s : Int) + (events.map (change s)).sum := by
  induction trace with
  | nil => exact ⟨owns, by simp⟩
  | cons head _ ih =>
    obtain ⟨last, counts⟩ := ih (owns_step parent head owns)
    refine ⟨last, fun s => ?_⟩
    rw [counts, count_step parent head]
    simp [Int.add_assoc]

/-- A successful strict close at the end of a trace has discharged every
issued statement, for that actual connection. -/
theorem close_settled (trace : Trace parent (.database db) events before)
    (closing : Step parent before .close after) :
    before = .database db ∧ ∀ s, (events.map (change s)).sum = 0 := by
  cases closing
  obtain ⟨owner, counts⟩ := trace_custody parent trace (db := db) rfl
  exact ⟨by rw [show _ = db from owner], fun s => by simpa [live] using (counts s).symm⟩

end Statements
