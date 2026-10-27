import Std

namespace CursorCustody

inductive State (T H E : Type) where
  | ready (txn : T)
  | live (txn : T) (cursor : H)
  | held (txn : T) (cursor : H) (closeError : Option E)
  | committed (txn : T)
  | aborted (txn : T)

def State.owner : State T H E → T
  | .ready t | .live t _ | .held t _ _ | .committed t | .aborted t => t

inductive Event (H E : Type) where
  | open (cursor : H)
  | close (error : Option E)
  | release (cursor : H)
  | commit
  | abort
  | other

inductive Step : State T H E → Event H E → State T H E → Prop where
  | open : Step (.ready t) (.open h) (.live t h)
  | close : Step (.live t h) (.close cause) (.held t h cause)
  | release : Step (.held t h cause) (.release h) (.ready t)
  | commit : Step (.ready t) .commit (.committed t)
  | abort : Step (.ready t) .abort (.aborted t)
  | other : Step s .other s

inductive Run : State T H E → List (Event H E) → State T H E → Prop where
  | nil : Run s [] s
  | cons : Step s e m → Run m es t → Run s (e :: es) t

theorem same_transaction (r : Run s events t) : t.owner = s.owner := by
  induction r with
  | nil => rfl
  | cons step _ ih => cases step <;> simpa [State.owner] using ih

theorem held_cannot_commit : ¬ Step (.held t h cause : State T H E) .commit next := by
  intro step
  cases step

/-- A closing error can even have a zero-valued payload. Both outcomes
    retain the same holder until a separate release event. -/
theorem held_without_release {s final : State T H E} {events : List (Event H E)}
    {t : T} {h : H} {cause : Option E} (run : Run s events final)
    (held : s = (.held t h cause : State T H E)) (absent : Event.release h ∉ events) :
    final = .held t h cause := by
  induction run with
  | nil => exact held
  | cons step tail ih =>
    subst_vars
    cases step with
    | release => exact False.elim (absent (List.mem_cons_self ..))
    | other => exact ih rfl (fun e => absent (List.mem_cons_of_mem _ e))

theorem release_before_commit (run : Run (.held t h cause : State T H E) events (.committed u)) :
    u = t ∧ Event.release h ∈ events := by
  constructor
  · exact same_transaction run
  · apply Classical.byContradiction
    intro gone
    cases held_without_release run rfl gone

end CursorCustody

#print axioms CursorCustody.release_before_commit
