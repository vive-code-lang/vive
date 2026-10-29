-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Init

namespace Vive.MapVisitChecker

/-- Names of source locals and hidden allocation brands occupy separate
    namespaces. The checker never takes a physical bucket index as input. -/
inductive Occupancy where | full | hole
  deriving DecidableEq, Repr

inductive Binding where
  | map | cursor (brand : Nat) | entry (brand : Nat) (cell : Occupancy) | owned
  deriving DecidableEq, Repr

structure Context where
  nextBrand : Nat := 0
  locals : List (Nat × Binding) := []
  deriving Repr

def Context.lookup (c : Context) (name : Nat) := c.locals.lookup name
def Context.remove (c : Context) (name : Nat) : Context :=
  {c with locals := c.locals.filter (fun p => p.1 != name)}
def Context.bind (c : Context) (name : Nat) (ty : Binding) : Context :=
  {c with locals := (name,ty) :: (c.remove name).locals}
def Context.hasEntry (c : Context) (brand : Nat) : Bool := c.locals.any fun (_,ty) =>
  match ty with | .entry r _ => r == brand | _ => false

inductive Op where
  | openMap (map : Nat)
  | advance (cursor destination : Nat)
  | extract (entry destination : Nat)
  | fill (entry value : Nat)
  | acquire (destination : Nat)
  | dischargeOwner (value : Nat)
  | settle (cursor entry : Nat)
  | close (cursor : Nat)

structure Edges where
  success : Context
  refusal : Option Context := none

/-- A failed advance returns the cursor with its previous obligations.
    Taking a mandatory value creates a hole and a separate linear owner.
    Filling the hole consumes that owner, even if it came from another cell. -/
inductive Typed (c : Context) : Op → Edges → Prop where
  | openMap (input : c.lookup name = some .map) :
    Typed c (.openMap name) ⟨{c.bind name (.cursor c.nextBrand) with nextBrand := c.nextBrand+1},none⟩
  | advance (cursor : c.lookup it = some (.cursor r)) (vacant : c.lookup dst = none) :
    Typed c (.advance it dst) ⟨c.bind dst (.entry r .full),some c⟩
  | extract (entry : c.lookup loan = some (.entry r .full)) (vacant : c.lookup dst = none) :
    Typed c (.extract loan dst) ⟨(c.bind loan (.entry r .hole)).bind dst .owned,none⟩
  | fill (entry : c.lookup loan = some (.entry r .hole)) (value : c.lookup src = some .owned) :
    Typed c (.fill loan src) ⟨(c.remove src).bind loan (.entry r .full),none⟩
  | acquire (vacant : c.lookup dst = none) :
    Typed c (.acquire dst) ⟨c.bind dst .owned,some c⟩
  | dischargeOwner (value : c.lookup src = some .owned) :
    Typed c (.dischargeOwner src) ⟨c.remove src,none⟩
  | settle (cursor : c.lookup it = some (.cursor r)) (entry : c.lookup loan = some (.entry r .full)) :
    Typed c (.settle it loan) ⟨c.remove loan,none⟩
  | close (cursor : c.lookup it = some (.cursor r)) (complete : c.hasEntry r = false) :
    Typed c (.close it) ⟨c.bind it .map,none⟩

/-- Every inferred effect carries its typing derivation. The proofs disappear
    on evaluation. The right-hand side of advance is data-independent. -/
def infer (c : Context) : (op : Op) → Option { e : Edges // Typed c op e }
  | .openMap name => match h : c.lookup name with
    | some .map => some ⟨_,.openMap h⟩
    | _ => none
  | .advance it dst => match h : c.lookup it, v : c.lookup dst with
    | some (.cursor _), none => some ⟨_,.advance h v⟩
    | _, _ => none
  | .extract loan dst => match h : c.lookup loan, v : c.lookup dst with
    | some (.entry _ .full), none => some ⟨_,.extract h v⟩
    | _, _ => none
  | .fill loan src => match h : c.lookup loan, v : c.lookup src with
    | some (.entry _ .hole), some .owned => some ⟨_,.fill h v⟩
    | _, _ => none
  | .acquire dst => match h : c.lookup dst with
    | none => some ⟨_,.acquire h⟩
    | _ => none
  | .dischargeOwner src => match h : c.lookup src with
    | some .owned => some ⟨_,.dischargeOwner h⟩
    | _ => none
  | .settle it loan => match h : c.lookup it, v : c.lookup loan with
    | some (.cursor r), some (.entry q .full) =>
      if same : q = r then some ⟨_,.settle h (same ▸ v)⟩ else none
    | _, _ => none
  | .close it => match h : c.lookup it with
    | some (.cursor r) => if empty : c.hasEntry r = false then some ⟨_,.close h empty⟩ else none
    | _ => none

theorem settle_requires_own_full_entry (typed : Typed c (.settle it loan) edges) :
    ∃ r, c.lookup it = some (.cursor r) ∧ c.lookup loan = some (.entry r .full) := by
  cases typed with | settle cursor entry => exact ⟨_,cursor,entry⟩

theorem close_requires_all_entries (typed : Typed c (.close it) edges) :
    ∃ r, c.lookup it = some (.cursor r) ∧ c.hasEntry r = false := by
  cases typed with | close cursor empty => exact ⟨_,cursor,empty⟩

theorem advance_returns_both_outcomes (typed : Typed c (.advance it dest) edges) :
    ∃ r, c.lookup it = some (.cursor r) ∧ edges.success = c.bind dest (.entry r .full) ∧
      edges.refusal = some c := by
  cases typed with | advance cursor _ => exact ⟨_,cursor,rfl,rfl⟩

theorem acquire_returns_both_outcomes (typed : Typed c (.acquire dst) edges) :
    c.lookup dst = none ∧ edges.success = c.bind dst .owned ∧ edges.refusal = some c := by
  cases typed with | acquire vacant => exact ⟨vacant,rfl,rfl⟩

def Binding.brand? : Binding → Option Nat
  | .cursor r | .entry r _ => some r
  | _ => none

def Below (limit : Nat) (vars : List (Nat × Binding)) : Prop :=
  ∀ p ∈ vars, ∀ r, p.2.brand? = some r → r < limit

def Scoped (c : Context) := Below c.nextBrand c.locals

theorem lookup_older (ok : Scoped c) (named : c.lookup name = some ty)
    (brand : ty.brand? = some r) : r < c.nextBrand := by
  obtain ⟨before,after,shape,_⟩ := List.lookup_eq_some_iff.mp named
  apply ok (name,ty) _ r brand
  rw [shape]; simp

private theorem remove_below {c : Context} {name lim : Nat} (ok : Below lim c.locals) :
    Below lim (c.remove name).locals := by
  intro p hp
  exact ok p (List.mem_filter.mp hp).1

private theorem bind_below {c : Context} {name lim : Nat} {ty : Binding} (ok : Below lim c.locals)
    (incoming : ∀ r, ty.brand? = some r → r < lim) : Below lim (c.bind name ty).locals := by
  intro p hp
  rcases List.mem_cons.mp hp with rfl | remain
  · exact incoming
  · exact remove_below ok p remain

/-- A new scope's brand is strictly newer than every cursor or entry, even
    after an earlier scope closed. Both successors of each admitted operation
    preserve the supply invariant. -/
theorem Typed.scoped (typed : Typed c op edges) (ok : Scoped c) :
    Scoped edges.success ∧ ∀ failed, edges.refusal = some failed → Scoped failed := by
  cases typed with
  | openMap input =>
    refine ⟨?_,by simp⟩
    apply bind_below (fun p hp r hr => Nat.lt_trans (ok p hp r hr) (Nat.lt_succ_self _))
    intro r hr; cases hr; exact Nat.lt_succ_self _
  | advance cursor vacant =>
    refine ⟨bind_below ok ?_, ?_⟩
    · intro r hr; cases hr; exact lookup_older (c := c) ok cursor rfl
    · intro failed h; cases h; exact ok
  | extract entry vacant =>
    refine ⟨bind_below (bind_below ok ?_) (by simp [Binding.brand?]),by simp⟩
    intro r hr; cases hr; exact lookup_older (c := c) ok entry rfl
  | fill entry value =>
    refine ⟨bind_below (remove_below ok) ?_,by simp⟩
    intro r hr; cases hr; exact lookup_older (c := c) ok entry rfl
  | acquire vacant =>
    exact ⟨bind_below ok (by simp [Binding.brand?]),by intro failed h; cases h; exact ok⟩
  | dischargeOwner value => exact ⟨remove_below ok,by simp⟩
  | settle cursor entry => exact ⟨remove_below ok,by simp⟩
  | close cursor empty => exact ⟨bind_below ok (by simp [Binding.brand?]),by simp⟩

def run (c : Context) : List (Op × Bool) → Option Context
  | [] => some c
  | (op,ok) :: rest => do
    let chosen ← infer c op
    let c ← if ok then some chosen.1.success else chosen.1.refusal
    run c rest

def Binding.canLeave : Binding → Bool
  | .map | .owned => true
  | .cursor _ | .entry .. => false

/-- At the end of the generative scope every remaining linear value must
    move into a declared output. An inner procedure may hand an open loan
    back to its caller while that scope is still active. -/
def discharged (c : Context) (outputs : List Nat) : Bool :=
  if c.locals.all (fun p => p.2.canLeave && outputs.contains p.1) then
    decide outputs.Nodup && outputs.all (fun i => (c.lookup i).any Binding.canLeave)
  else false

theorem terminal_custody (closed : discharged c outputs = true) (live : (i,ty) ∈ c.locals) :
    ty.canLeave = true ∧ i ∈ outputs := by
  unfold discharged at closed
  split at closed
  next all =>
    have v := List.all_eq_true.mp all (i,ty) live
    simpa [List.contains_iff_mem] using v
  next => contradiction

def finishes (start : Context) (trace : List (Op × Bool)) (outputs : List Nat) : Bool :=
  (run start trace).any fun c => discharged c outputs

/-- Two maps have the same element type but receive different hidden brands. -/
def twoMaps : Context := {locals := [(0,.map),(1,.map)]}

def accepted (program : List (Op × Bool)) : Bool := (run twoMaps program).isSome

def successes (ops : List Op) := ops.map (·,true)

def controls : List (String × Bool × Bool) := Id.run do
  let openBoth := successes [.openMap 0,.openMap 1,.advance 0 2,.advance 0 3]
  let test := fun label (ops : List Op) expected => (label,accepted (openBoth ++ successes ops),expected)
  return [
    test "two outstanding; return in either order" [.settle 0 2,.settle 0 3,.close 0,.close 1] true,
    test "move a mandatory value out and restore it" [.extract 2 4,.fill 2 4,.settle 0 2,.settle 0 3,.close 0] true,
    test "two simultaneous holes, swap the owned values" [.extract 2 4,.extract 3 5,.fill 2 5,.fill 3 4,.settle 0 3,.settle 0 2,.close 0] true,
    test "close an independent map with no entries" [.close 1] true,
    test "refuse to overwrite a displaced owner" [.extract 2 4,.acquire 4] false,
    test "refuse to discharge the same displaced owner twice"
      [.extract 2 4,.dischargeOwner 4,.dischargeOwner 4] false,
    ("refused allocation retains two open holes and both owners",
      accepted (openBoth ++ successes [.extract 2 4,.extract 3 5] ++ [(.acquire 6,false)] ++
        successes [.fill 2 4,.fill 3 5,.settle 0 2,.settle 0 3,.close 0,.close 1]),true),
    ("refused next preserves earlier entry",accepted (successes [.openMap 0,.advance 0 2] ++
      [(.advance 0 3,false)] ++ successes [.settle 0 2,.close 0]),true),
    test "return a foreign-root entry" [.settle 1 2] false,
    test "close over live entries" [.close 0] false,
    test "overwrite a live entry with next" [.advance 0 2] false,
    test "settle while its mandatory cell is empty" [.extract 2 4,.settle 0 2] false,
    test "consume the same permission twice" [.settle 0 2,.settle 0 2] false,
    test "fill twice from the same moved value" [.extract 2 4,.extract 3 5,.fill 2 4,.fill 3 4] false]

def terminalControls : List (String × Bool × Bool) := Id.run do
  let start : Context := {locals := [(0,.map),(1,.owned)]}
  let replace := successes [.openMap 0,.advance 0 2,.extract 2 3,.fill 2 1,.settle 0 2,.close 0]
  return [
    ("return map and displaced owner", finishes start replace [0,3], true),
    ("omit displaced owner from result", finishes start replace [0], false),
    ("duplicate displaced owner in results", finishes start replace [0,3,3], false),
    ("return a live hole from its binding scope",
      finishes start (successes [.openMap 0,.advance 0 2,.extract 2 3]) [0,1,2,3], false)]

end Vive.MapVisitChecker

#print axioms Vive.MapVisitChecker.settle_requires_own_full_entry
#print axioms Vive.MapVisitChecker.close_requires_all_entries
#print axioms Vive.MapVisitChecker.advance_returns_both_outcomes
#print axioms Vive.MapVisitChecker.acquire_returns_both_outcomes
#print axioms Vive.MapVisitChecker.lookup_older
#print axioms Vive.MapVisitChecker.Typed.scoped
#print axioms Vive.MapVisitChecker.terminal_custody

def main : IO Unit := do
  for (label,actual,want) in Vive.MapVisitChecker.controls ++ Vive.MapVisitChecker.terminalControls do
    unless actual == want do throw (IO.userError s!"unexpected checker result for {label}")
    IO.println s!"{if actual then "accepted" else "refused"}  {label}"
