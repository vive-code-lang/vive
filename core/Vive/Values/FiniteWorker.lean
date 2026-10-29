import Vive.Values.IR

/-! Check the ordered library calls of a finite Values worker. -/
namespace Vive.Values.FiniteWorker


variable {α : Type} [DecidableEq α]

structure Caller where
  proc : CheckedProc
  yes : Nat
  no : Nat

structure Cursor where
  proc : CheckedProc
  pc : Nat
  stack : List Caller

def Cursor.atPC (c : Cursor) (pc : Nat) : Cursor := {c with pc}

inductive Head (α : Type) where
  | localStep (successors : List Cursor)
  | interact (event : α) (after : Cursor)
  | halt (success : Bool)
  | outside

def branches (c : Cursor) (yes no : Nat) : List Cursor :=
  if yes = no then [c.atPC yes] else [c.atPC yes, c.atPC no]

def resume (c : Cursor) (ok : Bool) : Head α :=
  match c.stack with
  | [] => .halt ok
  | k :: rest => .localStep [⟨k.proc, if ok then k.yes else k.no, rest⟩]

def call (p : Checked) (provider : CheckedProc → Option α) (c : Cursor)
    (name : String) (windows : List CallWindow) (yes no : Nat) : Head α :=
  match windows, p.findProc? name with
  | [], some q =>
    if q.decl.foreignSymbol.isSome then
      match provider q with
      | some event => .interact event (c.atPC yes)
      | none => .outside
    else
      .localStep [⟨q, 0, ⟨c.proc,yes,no⟩ :: c.stack⟩]
  | _, _ => .outside

def head (p : Checked) (provider : CheckedProc → Option α) (c : Cursor) : Head α :=
  match c.proc.code[c.pc]? with
  | some (.jump pc) => .localStep [c.atPC pc]
  | some (.ret ok) => resume c ok
  | some (.step (.call name _ _ windows) yes no) => call p provider c name windows yes no
  | some (.step .joinStart _ _) => .outside
  | some (.step _ yes no) => .localStep (branches c yes no)
  | _ => .outside

variable {observe : Cursor → Head α} {provider : CheckedProc → Option α}

private def check (observe : Cursor → Head α) : Nat → Cursor → List α → Bool
  | 0, _, _ => false
  | fuel + 1, c, wanted =>
    match observe c with
    | .localStep after => after.all fun next => check observe fuel next wanted
    | .interact event after =>
      match wanted with
      | actual :: rest => decide (actual = event) && check observe fuel after rest
      | [] => false
    | .halt ok => ok && wanted.isEmpty
    | .outside => false

private def candidate (observe : Cursor → Head α) : Nat → Cursor → Option (List α)
  | 0, _ => none
  | fuel + 1, c =>
    match observe c with
    | .localStep (first :: _) => candidate observe fuel first
    | .interact event after => (candidate observe fuel after).map (event :: ·)
    | .halt true => some []
    | _ => none

/-- Infer one ordered word for all branches. The caller classifies trusted foreign
    leaves. An unknown leaf, nested fork, windowed call, fault, error exit, different
    word or exhausted instruction budget makes this optional check inconclusive. -/
def infer (p : Checked) (provider : CheckedProc → Option α) (fuel : Nat) (q : CheckedProc) :=
  let c : Cursor := ⟨q,0,[]⟩
  let observe := head p provider
  (candidate observe fuel c).filter (check observe fuel c)

/-- A successful provider transition consumes its label from the checked word. Ordinary
    machine instructions move the cursor without consuming an event. -/
inductive Step (observe : Cursor → Head α) : Cursor → List α → Cursor → List α → Prop where
  | localStep (atHead : observe c = .localStep after) (member : q ∈ after) :
      Step observe c word q word
  | interact (atHead : observe c = .interact event q) :
      Step observe c (event :: rest) q rest

inductive Prefix (observe : Cursor → Head α) : Nat → Cursor → List α → Cursor → List α → Prop where
  | nil : Prefix observe 0 c word c word
  | cons : Step observe c word q tail → Prefix observe n q tail z rest →
      Prefix observe (n+1) c word z rest

private theorem next_checked (accepted : check observe (fuel+1) c word = true)
    (ran : Step observe c word q rest) : check observe fuel q rest = true := by
  cases ran with
  | localStep atHead member =>
    simp only [check, atHead, List.all_eq_true] at accepted
    exact accepted _ member
  | interact atHead =>
    simpa [check, atHead] using accepted

private theorem prefix_checked (accepted : check observe fuel c word = true)
    (ran : Prefix observe n c word z rest) :
    n < fuel ∧ check observe (fuel-n) z rest = true := by
  induction ran generalizing fuel with
  | nil =>
    cases fuel with
    | zero => contradiction
    | succ => exact ⟨Nat.zero_lt_succ _, accepted⟩
  | cons step _ ih =>
    cases fuel with
    | zero => contradiction
    | succ fuel =>
      obtain ⟨lt, valid⟩ := ih (next_checked accepted step)
      exact ⟨Nat.succ_lt_succ lt, by simpa using valid⟩

private theorem entry_checked
    (accepted : infer p provider fuel q = some word) :
    check (head p provider) fuel ⟨q,0,[]⟩ word = true := by
  unfold infer at accepted
  cases picked : candidate (head p provider) fuel ⟨q,0,[]⟩ with
  | none => simp [picked] at accepted
  | some guess =>
    simp [picked, Option.filter] at accepted
    exact accepted.2 ▸ accepted.1

/-- No admitted worker has a prefix of this length. This includes local
    instructions, nested calls, returns and successful provider interactions. -/
theorem bounded_prefix (accepted : infer p provider fuel q = some word)
    (ran : Prefix (head p provider) n ⟨q,0,[]⟩ word z rest) : n < fuel :=
  (prefix_checked (entry_checked accepted) ran).1

/-- At an ordinary exit, every required interaction occurred and the worker
    returned successfully. -/
theorem complete_word (accepted : infer p provider fuel q = some word)
    (ran : Prefix (head p provider) n ⟨q,0,[]⟩ word z rest)
    (returned : head p provider z = .halt ok) : ok = true ∧ rest = [] := by
  have valid := (prefix_checked (entry_checked accepted) ran).2
  cases leftEq : fuel - n with
  | zero => simp [leftEq, check] at valid
  | succ left => simpa [leftEq, check, returned] using valid

/-- The next interaction at any reachable provider has the expected type of event. -/
theorem next_event (accepted : infer p provider fuel q = some word)
    (ran : Prefix (head p provider) n ⟨q,0,[]⟩ word z rest)
    (ready : head p provider z = .interact event after) : ∃ tail, rest = event :: tail := by
  have valid := (prefix_checked (entry_checked accepted) ran).2
  cases leftEq : fuel - n with
  | zero => simp [leftEq, check] at valid
  | succ left =>
    cases rest with
    | nil => simp [leftEq, check, ready] at valid
    | cons x xs =>
      simp [leftEq, check, ready] at valid
      exact ⟨xs, by rw [valid.1]⟩

theorem supported_prefix (accepted : infer p provider fuel q = some word)
    (ran : Prefix (head p provider) n ⟨q,0,[]⟩ word z rest) :
    head p provider z ≠ .outside := by
  intro outside
  have valid := (prefix_checked (entry_checked accepted) ran).2
  cases leftEq : fuel - n <;> simp [leftEq, check, outside] at valid

omit [DecidableEq α] in
theorem Prefix.snoc (path : Prefix observe n c word z rest) (step : Step observe z rest q tail) :
    Prefix observe (n+1) c word q tail := by
  induction path with
  | nil => exact .cons step .nil
  | cons first _ ih => exact .cons first (ih step)

end Vive.Values.FiniteWorker
