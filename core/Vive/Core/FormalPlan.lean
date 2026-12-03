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

abbrev Rule := Edge × List Edge
abbrev Counts := Std.HashMap Edge Nat
abbrev Incidence := Std.HashMap Edge (List Nat)

/-- Reverse incidence by rule number. A formal can have several
    alternative rules, each with its own prerequisites. -/
structure Network where
  rules : Array Rule := #[]
  counts : Counts := {}
  dependents : Incidence := {}

@[inline] def mark (id : Nat) (m : Incidence) (need : Edge) :=
  m.alter need fun ds => some (id :: ds.getD [])

@[inline] def Network.add (net : Network) (rule : Rule) : Network :=
  let count := net.counts.alter rule.1 fun n => some (n.getD 0 + 1)
  let back := rule.2.foldl (mark net.rules.size) net.dependents
  ⟨net.rules.push rule,count,back⟩

def network (summaries : Summaries) : Network :=
  summaries.foldl (fun net (name,rows) => rows.foldl (fun m (i,needs) => m.add ((name,i),needs)) net) {}

structure Frontier where
  keep : Array Bool
  counts : Counts
  pending : List Edge

def Network.start (g : Network) : Frontier :=
  let missing := g.dependents.toList.filterMap fun (key,_) => if g.counts.contains key then none else some key
  ⟨Array.replicate g.rules.size true,g.counts,missing⟩

/-- Removing the last rule for a formal enqueues it for propagation. -/
@[inline] def invalidate (rules : Array Rule) (s : Frontier) (i : Nat) : Frontier :=
  if s.keep[i]! then
    let k := rules[i]!.1
    let left := s.counts[k]!-1
    ⟨s.keep.set! i false,s.counts.insert k left,if left == 0 then k :: s.pending else s.pending⟩
  else s

def propagate (rules : Array Rule) (back : Incidence) (s : Frontier) : Option (Array Bool) :=
  match s.pending with
  | [] => some s.keep
  | k :: more => propagate rules back ((back.getD k []).foldl (invalidate rules) {s with pending := more})
partial_fixpoint

@[inline] def record (keep : Array Bool) (state : Nat × Array Nat) (row : Nat × List Edge) :=
  (state.1 + 1,if keep[state.1]! then state.2.push row.1 else state.2)

def extract (keep : Array Bool) (summaries : Summaries) : Plan :=
  let add := fun (state : Nat × Array (String × List Nat)) (group : String × Rules) =>
    let (pos,slots) := group.2.foldl (record keep) (state.1,#[])
    (pos,state.2.push (group.1,slots.toList))
  (summaries.foldl add (0,#[])).2.toList

def supported (summaries : Summaries) : Plan :=
  let g := network summaries
  if g.rules.isEmpty then [] else
    let keep := propagate g.rules g.dependents g.start
    extract (keep.getD #[]) summaries

def validated (s : Summaries) (plan : Plan) : Plan :=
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
