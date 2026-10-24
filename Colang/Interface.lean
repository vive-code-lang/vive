import Std

/-!
A library can specify a protocol over arbitrary abstract states without adding
a compiler primitive. Each operation in this fragment has a Boolean result.
A proof for the library implementation supplies the meaning of each outcome.
The caller's return type can distinguish which obligation was discharged.
-/
namespace Colang.Interface

inductive Outcomes (S : Type) where
  | only (value : Bool) (state : S)
  | both (yes no : S)

def Outcomes.after (o : Outcomes S) (b : Bool) : Option S :=
  match o with
  | .only v s => if v = b then some s else none
  | .both l r => some (if b then l else r)

structure Spec (S Op R : Type) where
  rule : S → Op → Option (Outcomes S)
  finish : S → R → Bool

inductive Code (Op R : Type) where
  | ret (r : R)
  | call (op : Op) (yes no : Code Op R)
  deriving Repr

def check (api : Spec S Op R) (s : S) : Code Op R → Bool
  | .ret r => api.finish s r
  | .call op l r =>
    match api.rule s op with
    | none => false
    | some (.only true t) => check api t l
    | some (.only false t) => check api t r
    | some (.both y n) => check api y l && check api n r

/-- Raw execution knows the library operations and the environment's outcomes.
    No abstract states, protocol tables, or dynamic checks are passed to it. -/
def run (invoke : Op → X → E → Option (Bool × X)) (env : Nat → E) (pc : Nat) (x : X) :
    Code Op R → Option (R × X)
  | .ret r => some (r, x)
  | .call op l r => do
    let (b, x') ← invoke op x (env pc)
    if b then run invoke env (pc+1) x' l else run invoke env (pc+1) x' r

structure Implements (api : Spec S Op R) (invoke : Op → X → E → Option (Bool × X))
    (rep : S → X → Prop) (post : R → X → Prop) : Prop where
  step : ∀ s op o x e, rep s x → api.rule s op = some o →
    ∃ b x' t, invoke op x e = some (b, x') ∧ o.after b = some t ∧ rep t x'
  exit : ∀ s r x, rep s x → api.finish s r = true → post r x

/-- A separately checked implementation discharges the caller's typed
    postcondition for every environment choice, without replaying its proof. -/
theorem client_sound {api : Spec S Op R} {invoke : Op → X → E → Option (Bool × X)}
    {rep : S → X → Prop} {post : R → X → Prop}
    (lib : Implements api invoke rep post) (p : Code Op R) (env : Nat → E)
    (atEntry : rep s x) (typed : check api s p = true) (pc : Nat) :
    ∃ r x', run invoke env pc x p = some (r, x') ∧ post r x' := by
  induction p generalizing s x pc with
  | ret r => exact ⟨r, x, rfl, lib.exit _ _ _ atEntry typed⟩
  | call op l r left right =>
    cases rule : api.rule s op with
    | none => simp [check, rule] at typed
    | some o =>
      obtain ⟨b, x', t, effect, after, holds⟩ := lib.step s op o x (env pc) atEntry rule
      cases o with
      | only v state =>
        cases v <;> cases b <;> simp [Outcomes.after] at after <;> subst t
        · simpa [run, effect] using right holds (by simpa [check, rule] using typed) (pc+1)
        · simpa [run, effect] using left holds (by simpa [check, rule] using typed) (pc+1)
      | both yes no =>
        simp only [check, rule, Bool.and_eq_true] at typed
        cases b <;> simp [Outcomes.after] at after <;> subst t
        · simpa [run, effect] using right holds typed.2 (pc+1)
        · simpa [run, effect] using left holds typed.1 (pc+1)

namespace Settlement

inductive Phase where
  | fresh | uncertain | committed | abandoned
  deriving DecidableEq, Repr

inductive Action where
  | submit | reconcile | abandon
  deriving Repr

inductive Outcome where
  | applied | unapplied
  deriving DecidableEq, Repr

def api : Spec Phase Action Outcome where
  rule
    | .fresh, .submit => some (.both .committed .uncertain)
    | .fresh, .abandon => some (.only true .abandoned)
    | .uncertain, .reconcile => some (.both .committed .fresh)
    | _, _ => none
  finish s r := decide ((s = .committed ∧ r = .applied) ∨ (s = .abandoned ∧ r = .unapplied))

structure Network where
  delivered : Bool
  ack : Bool
  deriving Repr

/-- The raw state counts externally visible applications. Submitting twice
    after a lost acknowledgment really can apply the operation twice.
    Reconciliation assumes durable, *definitive* knowledge of this attempt:
    a negative result excludes a future late delivery. -/
def invoke : Action → Nat → Network → Option (Bool × Nat)
  | .submit, n, e => some (e.delivered && e.ack, if e.delivered then n+1 else n)
  | .reconcile, n, _ => some (decide (0 < n), n)
  | .abandon, n, _ => some (true, n)

def rep : Phase → Nat → Prop
  | .fresh, n | .abandoned, n => n = 0
  | .uncertain, n => n ≤ 1
  | .committed, n => n = 1

def post : Outcome → Nat → Prop
  | .applied, n => n = 1
  | .unapplied, n => n = 0

theorem implements : Implements api invoke rep post where
  step := by
    intro s op o x e has rule
    cases s <;> cases op <;> simp [api] at rule <;> subst o
    · obtain ⟨d, ack⟩ := e
      cases d <;> cases ack <;> simp_all [invoke, Outcomes.after, rep]
    · simp_all [invoke, Outcomes.after, rep]
    · by_cases h : 0 < x <;> simp_all [invoke, Outcomes.after, rep] <;> omega
  exit := by
    intro s r x has ok
    cases s <;> cases r <;> simp_all [rep, api, post]

def abandon : Code Action Outcome := .call .abandon (.ret .unapplied) (.ret .unapplied)
def settle : Code Action Outcome := .call .submit (.ret .applied)
  (.call .reconcile (.ret .applied) abandon)

example : check api .fresh settle = true := rfl

theorem settle_correct (env : Nat → Network) :
    ∃ r n, run invoke env 0 0 settle = some (r, n) ∧ post r n :=
  client_sound implements settle env (show rep .fresh 0 from rfl)
    (show check api .fresh settle = true from rfl) 0

def blindRetry : Code Action Outcome := .call .submit (.ret .applied) settle

example : check api .fresh blindRetry = false := rfl
example : run invoke (fun pc => ⟨true, pc ≠ 0⟩) 0 0 blindRetry = some (.applied, 2) := rfl

end Settlement
end Colang.Interface
