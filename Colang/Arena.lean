import Std

namespace Colang.Arena

/-- A slot has exactly `top + 1` possible live generations. -/
abbrev Gen (top : Nat) := Fin (top + 1)

structure Key (slots top : Nat) where
  slot : Fin slots
  gen : Gen top
  deriving DecidableEq, Repr

inductive Slot (top : Nat) (α : Type) where
  | vacant (gen : Gen top)
  | live (gen : Gen top) (value : α)
  | retired

abbrev Table (slots top : Nat) (α : Type) := Fin slots → Slot top α

inductive OnExhaustion where
  | wrap
  | retire

def advance (policy : OnExhaustion) (g : Gen top) : Slot top α :=
  if h : g.val < top then .vacant ⟨g.val + 1, by omega⟩
  else match policy with
    | .wrap => .vacant 0
    | .retire => .retired

inductive Op (top : Nat) (α : Type) where
  | insert (value : α)
  | erase (gen : Gen top)

/-- An invalid request has no effect. Other slots retain their state. -/
def step (policy : OnExhaustion) (t : Table n top α) (request : Fin n × Op top α) :
    Table n top α := fun i =>
  if i = request.1 then
    match t i, request.2 with
    | .vacant g, .insert v => .live g v
    | .live g v, .erase k => if k = g then advance policy g else .live g v
    | s, _ => s
  else t i

def run (policy : OnExhaustion) (t : Table n top α) (requests : List (Fin n × Op top α)) :
    Table n top α := requests.foldl (step policy) t

def insert? (policy : OnExhaustion) (t : Table n top α) (i : Fin n) (v : α) :
    Option (Key n top × Table n top α) :=
  match t i with
  | .vacant g => some (⟨i, g⟩, step policy t (i, .insert v))
  | _ => none

def lookup (t : Table n top α) (key : Key n top) : Option α :=
  match t key.slot with
  | .live g v => if key.gen = g then some v else none
  | _ => none

def take? (policy : OnExhaustion) (t : Table n top α) (key : Key n top) :
    Option (α × Table n top α) := do
  let v ← lookup t key
  return (v, step policy t (key.slot, .erase key.gen))

theorem inserted_key_resolves {t t' : Table n top α} {policy : OnExhaustion}
    {i : Fin n} {v : α} {key : Key n top}
    (h : insert? policy t i v = some (key, t')) : lookup t' key = some v := by
  cases hs : t i with
  | live | retired => simp [insert?, hs] at h
  | vacant g =>
    simp [insert?, hs] at h
    obtain ⟨rfl, rfl⟩ := h
    simp [lookup, step, hs]

private def Slot.epoch : Slot top α → Nat
  | .vacant g | .live g _ => g.val
  | .retired => top + 1

private theorem advance_gt (g : Gen top) : g.val < (advance (α := α) .retire g).epoch := by
  unfold advance
  split <;> simp [Slot.epoch, g.isLt]

private theorem step_mono (t : Table n top α) (r : Fin n × Op top α) (i : Fin n) :
    (t i).epoch ≤ (step .retire t r i).epoch := by
  unfold step
  split
  · cases t i with
    | vacant g => cases r.2 <;> simp [Slot.epoch]
    | retired => cases r.2 <;> simp
    | live g v =>
      cases r.2 with
      | insert => exact Nat.le_refl _
      | erase k =>
        change g.val ≤ (if k = g then advance .retire g else Slot.live g v).epoch
        split
        · exact Nat.le_of_lt (advance_gt g)
        · exact Nat.le_refl _
  · exact Nat.le_refl _

private theorem run_mono (t : Table n top α) (rs : List (Fin n × Op top α)) (i : Fin n) :
    (t i).epoch ≤ (run .retire t rs i).epoch := by
  induction rs generalizing t with
  | nil => exact Nat.le_refl _
  | cons r rs ih => exact Nat.le_trans (step_mono t r i) (ih (step .retire t r))

private theorem past_lookup {t : Table n top α} (key : Key n top)
    (h : key.gen.val < (t key.slot).epoch) : lookup t key = none := by
  cases hs : t key.slot with
  | vacant | retired => simp [lookup, hs]
  | live g v =>
    have lt : key.gen.val < g.val := by simpa [hs, Slot.epoch] using h
    have ne : key.gen ≠ g := fun eq => (Nat.ne_of_lt lt) (congrArg Fin.val eq)
    simp [lookup, hs, ne]

/-- After erasing a live key, every history on this table lineage rejects it.
    Other slots, repeated erases, new occupants, and generation exhaustion are included. -/
theorem erased_key_stays_invalid {t : Table n top α} {v : α} {key : Key n top}
    (live : lookup t key = some v) (later : List (Fin n × Op top α)) :
    lookup (run .retire (step .retire t (key.slot, .erase key.gen)) later) key = none := by
  apply past_lookup
  apply Nat.lt_of_lt_of_le _ (run_mono _ later key.slot)
  cases hs : t key.slot with
  | vacant | retired => simp [lookup, hs] at live
  | live g x =>
    have eq : key.gen = g := by
      by_cases eq : key.gen = g
      · exact eq
      · simp [lookup, hs, eq] at live
    simpa [step, hs, eq] using (advance_gt (α := α) g)

/-- One slot, two epoch values, three different payloads. Both stale lookups below
    originate with the key returned by the first successful insertion. -/
def reuse (policy : OnExhaustion) : Option (Bool × Option Nat) := do
  let empty : Table 1 1 Nat := fun _ => .vacant 0
  let (old, first) ← insert? policy empty 0 10
  let (_, freed) ← take? policy first old
  let (next, second) ← insert? policy freed 0 20
  let (_, exhausted) ← take? policy second next
  match insert? policy exhausted 0 30 with
  | some (_, third) => return (true, lookup third old)
  | none => return (false, lookup exhausted old)

example : reuse .wrap = some (true, some 30) := by decide
example : reuse .retire = some (false, none) := by decide

/-- No choice of finite key format and lookup algorithm can keep issuing live
    keys forever while every previously issued key can still be presented. Each
    round removes its occupant before installing the next one. Lookup may use
    arbitrary hidden state, represented by the entire history index `round`. -/
theorem finite_keys_exhaust [BEq κ] [LawfulBEq κ] (keys : List κ)
    (issue : Nat → κ) (accept : Nat → κ → Bool)
    (inKeys : ∀ i, issue i ∈ keys) (current : ∀ i, accept i (issue i) = true)
    (stale : ∀ i j, i < j → accept j (issue i) = false) : False := by
  apply finite_keys_exhaust (keys.erase (issue 0)) (fun n => issue (n+1)) (fun n => accept (n+1))
  · intro n
    have ne : issue (n+1) ≠ issue 0 := by
      intro alias
      have dead := stale 0 (n+1) (Nat.zero_lt_succ _)
      rw [← alias, current] at dead
      contradiction
    exact (List.mem_erase_of_ne ne).2 (inKeys _)
  · exact fun n => current (n+1)
  · exact fun _ _ lt => stale _ _ (Nat.succ_lt_succ lt)
termination_by keys.length
decreasing_by
  rw [List.length_erase_of_mem (inKeys 0)]
  have := List.length_pos_of_mem (inKeys 0)
  omega

end Colang.Arena
