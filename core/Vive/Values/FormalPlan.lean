import Std.Data.HashMap.Lemmas

namespace Vive.Values.FormalPlan

abbrev Edge := String × Nat
abbrev Rules := List (Nat × List Edge)
abbrev Summaries := List (String × Rules)
abbrev Plan := List (String × List Nat)

abbrev Index := Std.HashMap String (List Nat)

def index (plan : Plan) : Index := plan.foldr (fun (name,slots) m => m.insert name slots) {}

theorem index_lookup (plan : Plan) (name : String) : (index plan)[name]? = plan.lookup name := by
  induction plan with
  | nil => simp [index,List.lookup]
  | cons entry rest ih =>
    rcases entry with ⟨key,slots⟩
    by_cases same : key = name
    · subst key; simp [index,List.lookup]
    · have a : (key == name) = false := by simpa using same
      have b : (name == key) = false := by simpa using Ne.symm same
      simpa [index,List.lookup,Std.HashMap.getElem?_insert,a,b] using ih

def accepted (has : String → Nat → Bool) (rows : Rules) : List Nat :=
  (rows.filter fun (_,needs) => needs.all fun (name,pos) => has name pos).map (·.1)

def prune (summaries : Summaries) (plan : Plan) : Plan :=
  let entries := index plan
  summaries.map fun (name,rows) => (name,accepted (fun k i => (entries[k]?).any (·.contains i)) rows)

private def settle (summaries : Summaries) : Nat → Plan → Plan
  | 0, _ => []
  | fuel + 1, plan =>
    let next := prune summaries plan
    if next == plan then plan else settle summaries fuel next

/-- Retain candidate positions whose forwarding requirements remain in the plan. -/
def solve (summaries : Summaries) : Plan :=
  let first := summaries.map fun (name,rows) => (name,rows.map (·.1))
  let count := (first.map (·.2.length)).sum
  if count = 0 then [] else settle summaries (count + 1) first

private theorem settled {s : Summaries} {n : Nat} {plan : Plan} :
    settle s n plan = [] ∨ prune s (settle s n plan) = settle s n plan := by
  induction n generalizing plan with
  | zero => exact Or.inl rfl
  | succ n ih =>
    simp only [settle]
    split
    next same => exact Or.inr (beq_iff_eq.mp same)
    next => exact ih

theorem closed (s : Summaries) : solve s = [] ∨ prune s (solve s) = solve s := by
  dsimp only [solve]
  split
  · exact Or.inl rfl
  · exact settled

end Vive.Values.FormalPlan
