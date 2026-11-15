import Std.Data.HashMap.Lemmas

namespace Vive.Core.FormalPlan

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

/-- Each rule survives until one of its forwarded requirements is absent.
    A position with several rules stays available while any rule survives. -/
private def supported (summaries : Summaries) : Plan := Id.run do
  let mut counts : Std.HashMap Edge Nat := {}
  let mut dependents : Std.HashMap Edge (List Nat) := {}
  let mut rules : Array (Edge × List Edge) := #[]
  for (name,rows) in summaries do
    for (i,needs) in rows do
      let key := (name,i)
      counts := counts.alter key fun n => some (n.getD 0 + 1)
      for need in needs do dependents := dependents.alter need fun ds => some (rules.size :: ds.getD [])
      rules := rules.push (key,needs)
  if rules.isEmpty then return []
  let mut keep := Array.replicate rules.size true
  let mut pending := dependents.toList.filterMap fun (key,_) => if counts.contains key then none else some key
  while true do
    let need :: rest := pending | break
    pending := rest
    for r in dependents.getD need [] do
      if keep[r]! then
        keep := keep.set! r false
        let k := rules[r]!.1
        let left := counts[k]!-1
        counts := counts.insert k left
        if left == 0 then pending := k :: pending
  let mut pos := 0
  let mut result := #[]
  for (name,rows) in summaries do
    let mut slots := #[]
    for (i,_) in rows do
      if keep[pos]! then slots := slots.push i
      pos := pos+1
    result := result.push (name,slots.toList)
  return result.toList

private def validated (s : Summaries) (plan : Plan) : Plan :=
  if prune s plan == plan then plan else []

/-- A locally eligible graph already closed under forwarding keeps every
    formal. Construct reverse incidence only when some premise is missing. -/
def solve (s : Summaries) : Plan :=
  let all := s.map fun (name,rules) => (name,rules.map Prod.fst)
  if !all.any (fun row => !row.2.isEmpty) then [] else
    if prune s all == all then all else validated s (supported s)

theorem closed (s : Summaries) : solve s = [] ∨ prune s (solve s) = solve s := by
  dsimp only [solve]
  split
  · exact Or.inl rfl
  · split
    · rename_i hit
      exact Or.inr (beq_iff_eq.mp hit)
    · unfold validated
      split
      · rename_i hit
        exact Or.inr (beq_iff_eq.mp hit)
      · exact Or.inl rfl

end Vive.Core.FormalPlan
