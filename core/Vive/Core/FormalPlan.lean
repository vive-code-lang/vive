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

/-- Short position lists need only the name index. Build wide membership
    sets on first use and share them across the worker's dependents. -/
@[inline] private def withIndexed (plan : Plan) (use : (String → Nat → Bool) → α) :=
  if Id.run (plan.allM fun (_,xs) => pure xs[Analysis.linearMembershipWidth]?.isNone) then
    withPositions plan use
  else
    let entries := Analysis.Associations.indexBy Prod.fst
      (fun p => Thunk.mk fun _ => Analysis.withMembers p.2.length p.2 Positions.mk) plan
    use fun name i => entries[name]?.any (fun member => member.get.contains i)

@[csimp] private theorem withPositions_eq : @withPositions = @withIndexed := by
  funext α plan use
  simp only [withPositions,withIndexed]
  split <;> try rfl
  congr 1
  funext name i
  change ((Analysis.Associations.indexBy Prod.fst Prod.snd plan)[name]?).any _ = _
  simp only [Analysis.Associations.lookup_indexBy]
  cases plan.find? (fun x => x.fst == name) <;> rfl

private theorem allM_eq (p : α → Bool) (xs : List α) :
    List.allM (m := Id) p xs = xs.all p := by
  induction xs with
  | nil => rfl
  | cons a rest ih => cases h : p a <;> simp [List.allM,h,ih]

@[inline] private def positions (has : String → Nat → Bool) (rows : Rules) :=
  rows.filterMap fun (i,needs) =>
    if Id.run (needs.allM fun k => pure (has k.1 k.2)) then some i else none

@[csimp] private theorem positions_eq : accepted = positions := by
  funext has rows
  simp only [positions,accepted,Id.run,pure,Id.instMonad,allM_eq]
  induction rows with
  | nil => rfl
  | cons r rs ih => cases ok : r.2.all (fun k => has k.1 k.2) <;> simp [ok,ih]

def prune (summaries : Summaries) (plan : Plan) : Plan :=
  withPositions plan fun has => summaries.map fun (name,rows) => (name,accepted has rows)

abbrev Rule := Edge × List Edge
abbrev Incidence := Std.HashMap Edge (List Nat)

/-- Keep alternative rules and the reverse uses of each prerequisite. -/
structure Network where
  keys : Array Edge := #[]
  produces : Incidence := {}
  dependents : Incidence := {}

@[noinline] def mark (id : Nat) (m : Incidence) (k : Edge) :=
  m.alter k fun vs => some (id :: vs.getD [])

@[inline] def Network.add (g : Network) (r : Rule) :=
  let ⟨keys,ids,back⟩ := g
  let i := keys.size
  let ids := mark i ids r.1
  let back := r.2.foldl (mark i) back
  Network.mk (keys.push r.1) ids back

def network (s : Summaries) : Network :=
  let n := s.foldl (fun n e => n + e.2.length) 0
  s.foldl (fun g (name,rs) => rs.foldl (fun m (i,vs) => m.add ((name,i),vs)) g)
    ⟨.emptyWithCapacity n,.emptyWithCapacity n,.emptyWithCapacity n⟩

def Network.missing (g : Network) :=
  g.dependents.fold (fun todo k rs => if (g.produces.getD k []).isEmpty then rs :: todo else todo) []

/-- A discarded prefix of alternatives never needs to be checked again. -/
def surviving (kept : Array Bool) : List Nat → List Nat
  | [] => []
  | ids@(i::rest) => if kept[i]?.getD false then ids else surviving kept rest

@[inline] def Network.notify (g : Network) (kept : Array Bool) (i : Nat) (todo : List (List Nat)) :=
  let key := g.keys[i]!
  let remaining := surviving kept (g.produces.getD key [])
  if remaining.isEmpty then (g,(g.dependents.getD key []) :: todo)
  else ({ g with produces := g.produces.insert key remaining },todo)

/-- Each pending rule is missing a prerequisite. Losing the last
    rule for a position schedules its parents. -/
def trim (g : Network) (alive : Array Bool) (todo : List (List Nat)) : Array Bool :=
  match todo with
  | [] => alive
  | []::qs => trim g alive qs
  | (i::is)::qs =>
    if _live : alive[i]?.getD false then
      let kept := alive.setIfInBounds i false
      let (next,queue) := g.notify kept i (is::qs)
      trim next kept queue
    else trim g alive (is::qs)
termination_by (alive.count true,sizeOf todo)
decreasing_by
  · apply Prod.Lex.right; simp
  · apply Prod.Lex.left
    have hit : alive[i]? = some true := by cases h : alive[i]? <;> simp_all
    have pos := Array.count_pos_iff.mpr (Array.mem_of_getElem? hit)
    obtain ⟨bound,on⟩ := Array.getElem?_eq_some_iff.mp hit
    simp [Array.setIfInBounds,bound,Array.count_set bound,on]
    omega
  · apply Prod.Lex.right; simp; omega

def pick (keep : Array Bool) (i : Nat) (slots : List Nat) : Rules → Nat × List Nat
  | [] => (i,slots.reverse)
  | (pos,_)::rest => pick keep (i+1) (if keep[i]! then pos::slots else slots) rest

def extract (keep : Array Bool) (summaries : Summaries) : Plan :=
  let add := fun (state : Nat × Plan) (group : String × Rules) =>
    let (pos,slots) := pick keep state.1 [] group.2
    (pos,(group.1,slots)::state.2)
  (summaries.foldl add (0,[])).2.reverse

def supported (summaries : Summaries) : Plan :=
  let g := network summaries
  if g.keys.isEmpty then [] else
    extract (trim g (Array.replicate g.keys.size true) g.missing) summaries

def validated (s : Summaries) (plan : Plan) : Plan :=
  if prune s plan == plan then plan else []

abbrev candidates (s : Summaries) : Plan :=
  s.map fun (name,rules) => (name,rules.map Prod.fst)

/-- A full plan survives pruning exactly when every prerequisite is present.
    Reuse the first-match index and specialize the three short-circuiting
    traversals with `allM`, without allocating another plan. -/
def allCovered (s : Summaries) (plan : Plan) : Bool :=
  withPositions plan fun has =>
    Id.run <| s.allM fun (_,rules) => rules.allM fun (_,needs) => needs.allM fun (name,i) => pure (has name i)

/-- If every prerequisite is present, pruning keeps each input rule. -/
theorem all_kept (ok : allCovered s plan) : prune s plan = candidates s := by
  simp only [allCovered,withPositions,Id.run,pure,Id.instMonad,allM_eq,List.all_eq_true] at ok
  apply List.map_congr_left
  rintro ⟨name,rows⟩ hit
  dsimp only [accepted]
  rw [List.filter_eq_self.mpr]
  exact fun row mem => List.all_eq_true.mpr (ok _ hit row mem)

/-- A locally eligible graph already closed under forwarding keeps every
    formal. Construct reverse incidence only when some premise is missing. -/
def solve (s : Summaries) : Plan :=
  if !s.any (fun row => !row.2.isEmpty) then [] else
    let all := candidates s
    if allCovered s all then all else validated s (supported s)

theorem closed (s : Summaries) : solve s = [] ∨ prune s (solve s) = solve s := by
  dsimp only [solve]
  split
  · exact Or.inl rfl
  · split
    · rename_i hit
      exact Or.inr (all_kept hit)
    · unfold validated
      split
      · rename_i hit
        exact Or.inr (beq_iff_eq.mp hit)
      · exact Or.inl rfl

end Vive.Core.FormalPlan
