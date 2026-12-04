-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception


namespace Vive.C.Objects.Managed
/-- A reservation observed at either interpreter's own allocation
    site. Credits count elements of live storage, and the attempt
    number advances only for positive requests. -/
structure Demand where
  sparse : Bool
  count : Nat
  held : Nat
  attempt : Nat
  deriving DecidableEq,Repr

def Demand.after (d : Demand) := if d.count = 0 then d.attempt else d.attempt+1

abbrev Permit := Demand → Bool

/-- An internal deterministic label or one transaction with the
    allocation provider. Both continuations include any resulting
    writes or refusal side effects. -/
inductive Action (α : Type) where
  | next (s : Option α)
  | allocate (d : Demand) (reply : Bool → Option α)

def Action.run (a : Action α) (permit : Permit) : Option α :=
  match a with | .next v => v | .allocate d reply => reply (permit d)

def ask (d : Demand) (reply : Bool → Option α) : Action α :=
  if d.count = 0 then .next (reply true) else .allocate d reply

theorem ask_run (ok : d.count = 0 → permit d = true) : (ask d reply).run permit = reply (permit d) := by
  unfold ask
  split
  · rw [ok (by assumption)]; rfl
  · rfl

inductive Tree (α : Type) where
  | leaf (v : Option α)
  | choice (d : Demand) (yes no : Tree α)
  deriving DecidableEq,Repr

def Tree.complete : Tree α → Bool
  | .leaf v => v.isSome
  | .choice _ yes no => yes.complete && no.complete

def Tree.count : Tree α → Nat
  | .leaf _ => 1
  | .choice _ yes no => yes.count + no.count

def Tree.pick (permit : Permit) : Tree α → Option α
  | .leaf v => v
  | .choice d yes no => if permit d then yes.pick permit else no.pick permit

def Tree.trace (permit : Permit) : Tree α → List (Demand × Bool)
  | .leaf _ => []
  | .choice d yes no => (d,permit d) :: (if permit d then yes.trace permit else no.trace permit)

def Tree.observe (f : α → Option β) : Tree α → Tree β
  | .leaf x => .leaf (x.bind f)
  | .choice d y n => .choice d (y.observe f) (n.observe f)

theorem Tree.pick_observe (s : Tree α) (f : α → Option β) :
    (s.observe f).pick permit = (s.pick permit).bind f := by
  induction s with
  | leaf _ => rfl
  | choice q _ _ a b => cases h : permit q <;> simp [observe,pick,h,a,b]

theorem Tree.trace_observe (s : Tree α) (f : α → Option β) :
    (s.observe f).trace permit = s.trace permit := by
  induction s with
  | leaf _ => rfl
  | choice q _ _ a b => cases h : permit q <;> simp [observe,trace,h,a,b]

theorem Tree.reached (s : Tree α) (h : s.complete) (permit : Permit) : ∃ x,s.pick permit = some x := by
  induction s with
  | leaf x => cases x <;> first | contradiction | exact ⟨_,rfl⟩
  | choice q yes no a b =>
    obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp h
    cases pass : permit q
    · simpa [pick,pass] using b hb
    · simpa [pick,pass] using a ha

def explore (step : σ → Action σ) (finish : σ → Option α) : Nat → Option σ → Tree α
  | _,none => .leaf none
  | 0,some x => .leaf (finish x)
  | k+1,some x =>
    match finish x with
    | some r => .leaf (some r)
    | none =>
      match step x with
      | .next value => explore step finish k value
      | .allocate d reply => .choice d (explore step finish k (reply true)) (explore step finish k (reply false))

def follow (step : σ → Action σ) (done_ : σ → Option α) (permit : Permit) : Nat → Option σ → Option α
  | _,none => none
  | 0,some x => done_ x
  | k+1,some x =>
    match done_ x with
    | some r => some r
    | none => follow step done_ permit k ((step x).run permit)

theorem follows (step : σ → Action σ) (done_ : σ → Option α) (permit : Permit) (s : Option σ) :
    (explore step done_ fuel s).pick permit = follow step done_ permit fuel s := by
  induction fuel generalizing s with
  | zero => cases s <;> rfl
  | succ k ih =>
    cases s with
    | none => rfl
    | some x =>
      rw [explore,follow]
      cases done_ x <;> try rfl
      cases step x with
      | next _ => exact ih _
      | allocate d reply => cases p : permit d <;> simp [Tree.pick,Action.run,p,ih]

theorem continues {step : σ → Action σ} {done_ : σ → Option α}
    (hit : follow step done_ permit fuel s = some out) (more : fuel ≤ n) : follow step done_ permit n s = some out := by
  induction fuel generalizing s n with
  | zero =>
    cases s <;> try contradiction
    rename_i x
    change done_ x = some out at hit
    cases n <;> simp [follow,hit]
  | succ k ih =>
    cases s <;> try contradiction
    rename_i x
    cases n <;> try contradiction
    rw [follow] at hit ⊢
    cases h : done_ x <;> simp only [h] at hit
    · exact ih hit (Nat.le_of_succ_le_succ more)
    · exact hit

end Vive.C.Objects.Managed
