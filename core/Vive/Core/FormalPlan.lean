-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Analysis.Associations
import Vive.Analysis.Membership

namespace Vive.Core.FormalPlan

abbrev Edge := String × Nat
abbrev Rules := List (Nat × List Edge)
abbrev Summaries := List (String × Rules)
abbrev Plan := List (String × List Nat)

abbrev Index := Std.HashMap String (List Nat)

def index (plan : Plan) : Index := Analysis.Associations.table plan

theorem index_lookup (plan : Plan) (name : String) : (index plan)[name]? = plan.lookup name :=
  Analysis.Associations.lookup_table plan name

def accepted (has : String → Nat → Bool) (rows : Rules) : List Nat :=
  (rows.filter fun (_,needs) => needs.all fun (name,pos) => has name pos).map (·.1)

private abbrev withPositions (plan : Plan) (use : (String → Nat → Bool) → α) :=
  let entries := index plan
  use fun name i => entries[name]?.any (·.contains i)

private structure Positions where
  contains : Nat → Bool

/-- A wide worker's prerequisite positions are shared once first requested. -/
@[inline] private def withIndexed (plan : Plan) (use : (String → Nat → Bool) → α) :=
  let entries := Analysis.Associations.indexBy Prod.fst
    (fun p => Thunk.mk fun _ => Analysis.withMembers p.2.length p.2 Positions.mk) plan
  use fun name i => entries[name]?.any (fun member => member.get.contains i)

@[csimp] private theorem withPositions_eq : @withPositions = @withIndexed := by
  funext α plan use
  simp only [withPositions,withIndexed]
  congr 1
  funext name i
  change ((Analysis.Associations.indexBy Prod.fst Prod.snd plan)[name]?).any _ = _
  simp only [Analysis.Associations.lookup_indexBy]
  cases plan.find? (fun x => x.fst == name) <;> rfl

def prune (summaries : Summaries) (plan : Plan) : Plan :=
  withPositions plan fun has => summaries.map fun (name,rows) => (name,accepted has rows)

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

private abbrev candidates (s : Summaries) : Plan :=
  s.map fun (name,rules) => (name,rules.map Prod.fst)

private abbrev hasRules (s : Summaries) := (candidates s).any (fun row => !row.2.isEmpty)

/-- Skip constructing all the candidate rows when every rule list is empty. -/
private def nonempty (s : Summaries) := s.any (fun row => !row.2.isEmpty)

@[csimp] private theorem hasRules_eq : hasRules = nonempty := by
  funext s
  simp [hasRules,candidates,nonempty,Function.comp_def]
  congr 1
  funext r
  cases r.2 <;> rfl

private abbrev admitsAll (s : Summaries) (plan : Plan) :=
  prune s plan == candidates s

/-- A full plan survives pruning exactly when every prerequisite is present.
    Reuse the first-match index and specialize the three short-circuiting
    traversals with `allM`, without allocating another plan. -/
private def allCovered (s : Summaries) (plan : Plan) : Bool :=
  withPositions plan fun has =>
    Id.run <| s.allM fun (_,rules) => rules.allM fun (_,needs) => needs.allM fun (name,i) => pure (has name i)

private theorem allM_eq (p : α → Bool) (xs : List α) :
    List.allM (m := Id) p xs = xs.all p := by
  induction xs with
  | nil => rfl
  | cons a rest ih => cases h : p a <;> simp [List.allM,h,ih]

private theorem complete_iff {xs : List α} {p : α → Bool} {f : α → β} :
    (xs.filter p).map f = xs.map f ↔ xs.all p = true := by
  rw [List.all_eq_true]
  constructor
  · intro same
    exact List.length_filter_eq_length_iff.mp (by simpa using congrArg List.length same)
  · intro kept
    rw [List.filter_eq_self.mpr kept]

@[csimp] private theorem admitsAll_eq : admitsAll = allCovered := by
  funext s plan
  apply Bool.eq_iff_iff.mpr
  simp only [admitsAll,allCovered,withPositions,Id.run,allM_eq,pure,Id.instMonad,beq_iff_eq,prune,
    candidates,List.map_inj_left,List.all_eq_true,Prod.mk.injEq,true_and,accepted,complete_iff]

/-- A locally eligible graph already closed under forwarding keeps every
    formal. Construct reverse incidence only when some premise is missing. -/
def solve (s : Summaries) : Plan :=
  if !hasRules s then [] else
    let all := candidates s
    if admitsAll s all then all else validated s (supported s)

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
