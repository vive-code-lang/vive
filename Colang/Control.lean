import Colang.Client

/-!
Control-flow edges consume no runtime ownership evidence. The checker validates
each block once against an entry context and checks both successors of a branch.
Executing the graph takes one external branch choice per block. Backedges can be
taken arbitrarily often. Machine slots can move and finish owners inside a block.
-/
namespace Colang.Control

open Resource (Machine Accounted Receipt)
open Memory (Layout)

inductive Tail (labels : Nat) where
  | done
  | jump (target : Fin labels)
  | branch (yes no : Fin labels)

structure Block (labels : Nat) where
  body : Client.Code
  tail : Tail labels

abbrev Graph (n : Nat) := Fin n → Block n
abbrev Entries (n : Nat) := Fin n → Client.Context

def Tail.target (choice : Bool) : Tail n → Option (Fin n)
  | .done => none
  | .jump l => some l
  | .branch yes no => some (if choice then yes else no)

def atTarget (env : Entries n) : Option (Fin n) → Client.Context → Bool
  | none, ctx => ctx.all Option.isNone
  | some l, ctx => decide (ctx = env l)

def Tail.allTargets (test : Option (Fin n) → Bool) : Tail n → Bool
  | .done => test none
  | .jump l => test (some l)
  | .branch l r => test (some l) && test (some r)

def Tail.post (env : Entries n) (tail : Tail n) (ctx : Client.Context) : Bool :=
  tail.allTargets (fun dst => atTarget env dst ctx)

def check (g : Graph n) (env : Entries n) : Bool :=
  decide (∀ l, Client.checkTo ((g l).tail.post env) (env l) (g l).body = true)

structure State (n : Nat) where
  label : Option (Fin n)
  machine : Machine
  heap : Kernel.Heap

/-- The raw machine takes the requested path and can fail, including after any
    number of successful visits to the same label. It has no type environment. -/
def run (g : Graph n) (s : State n) : List Bool → Option (State n)
  | [] => some s
  | choice :: choices => match s.label with
    | none => some s
    | some l => do
      let (m, h) ← Client.run s.machine s.heap (g l).body
      run g ⟨(g l).tail.target choice, m, h⟩ choices

structure Valid (env : Entries n) (sizes : Layout) (s : State n) : Prop where
  owned : Accounted s.machine
  backed : s.machine.nextId ≤ sizes.size
  context : atTarget env s.label (Client.describe s.machine sizes) = true

/-- The certificate contains a memory-access and lowering witness for each
    dynamic block visit, including repeated executions of the same instruction. -/
inductive Certified (g : Graph n) (sizes : Layout) : State n → List Bool → State n → Prop where
  | empty : Certified g sizes s [] s
  | returned : Certified g sizes ⟨none, m, h⟩ cs ⟨none, m, h⟩
  | block {l : Fin n} :
      Client.SafeRun sizes (g l).body m h m' h' →
      Certified g sizes ⟨(g l).tail.target c, m', h'⟩ cs final →
      Certified g sizes ⟨some l, m, h⟩ (c :: cs) final

theorem Certified.exec (proof : Certified g sizes s choices out) : run g s choices = some out := by
  induction proof with
  | empty => rfl
  | returned => rename_i choices; cases choices <;> rfl
  | block safe _ follows => simpa [run, Client.safeRun_exec safe] using follows

theorem Tail.target_ok (tail : Tail n) (c : Bool) (ok : tail.allTargets test = true) :
    test (tail.target c) = true := by
  cases tail <;> cases c <;> simp_all [Tail.target, Tail.allTargets]

/-- Lift a per-block safety invariant through arbitrarily many cyclic visits.
    The certificate contains the dynamic memory and resource witnesses for each visit. -/
theorem prefixes_of_steps (g : Graph n) (inv : State n → Prop)
    (step : ∀ l m h c, inv ⟨some l, m, h⟩ →
      ∃ m' h', Client.SafeRun sizes (g l).body m h m' h' ∧
        inv ⟨(g l).tail.target c, m', h'⟩ ∧ m'.nextId = m.nextId)
    (s : State n) (start : inv s) (choices : List Bool) :
    ∃ out, Certified g sizes s choices out ∧ inv out ∧ out.machine.nextId = s.machine.nextId := by
  induction choices generalizing s with
  | nil => exact ⟨s, .empty, start, rfl⟩
  | cons c cs ih =>
    obtain ⟨label, m, h⟩ := s
    cases label with
    | none => exact ⟨_, .returned, start, rfl⟩
    | some l =>
      obtain ⟨m', h', safe, next, ids⟩ := step l m h c start
      obtain ⟨out, trace, valid, unchanged⟩ := ih _ next
      exact ⟨out, .block safe trace, valid, unchanged.trans ids⟩

/-- From a valid entry, every finite prefix of arbitrary branch decisions has
    a safe execution and reaches a valid state. The same graph check applies to
    every prefix length. The heap and concrete owners can change at each visit. -/
theorem all_prefixes (g : Graph n) (env : Entries n) (ok : check g env = true)
    (s : State n) (start : Valid env sizes s) (choices : List Bool) :
    ∃ out, Certified g sizes s choices out ∧ Valid env sizes out ∧ out.machine.nextId = s.machine.nextId := by
  apply prefixes_of_steps g (Valid env sizes) _ s start choices
  intro l m h c valid
  have entry : Client.describe m sizes = env l := by simpa [atTarget] using valid.context
  have blockOK := of_decide_eq_true ok l
  rw [← entry] at blockOK
  obtain ⟨m', h', safe, owned, ids, post⟩ :=
    Client.checkTo_sound (g l).body m h sizes _ valid.owned valid.backed blockOK
  exact ⟨m', h', safe, ⟨owned, ids ▸ valid.backed, (g l).tail.target_ok c post⟩, ids⟩

/-- Each independent machine return has a terminal receipt for each identity
    issued at entry, exactly once. Divergent paths can continue owning resources. -/
theorem return_settled (g : Graph n) (env : Entries n) (ok : check g env = true)
    (start : Valid env sizes s) (observed : run g s cs = some out) (halted : out.label = none) :
    (out.machine.receipts.map Receipt.id).Perm (List.range s.machine.nextId) := by
  obtain ⟨found, trace, valid, ids⟩ := all_prefixes g env ok s start cs
  have actual := trace.exec
  rw [observed] at actual
  cases actual
  have done : (Client.describe out.machine sizes).all Option.isNone = true := by
    simpa [halted, atTarget] using valid.context
  rw [← ids]
  exact Client.closed_receipts valid.owned done

namespace Example

/-- Every iteration replaces each destination word x with 2*x+1. Leaving the
    loop jumps to a block that finishes the sole owner before returning. -/
private def transform (len : Nat) : Client.Code :=
  let a : Call.Args 0 2 := ⟨⟨0, 0, len⟩, Fin.elim0, fun i => if i = 0 then 2 else 1⟩
  .loop a Kernel.affine .ret

def repeatArray (len : Nat) : Graph 2 := fun l =>
  if l = 0 then ⟨transform len, .branch 0 1⟩
  else ⟨.resource (.finish 0) .ret, .done⟩

theorem repeat_accepted (len : Nat) : check (repeatArray len) (fun _ => [some len]) = true := by
  apply decide_eq_true
  intro l
  by_cases recur : l = 0 <;> simp [repeatArray, recur, transform, Client.checkTo, Resource.checkOp,
    Tail.post, Tail.allTargets, atTarget, Call.admits, Call.Window.fits]
  exact fun i => i.elim0

private def initial (n : Nat) (label : Fin n) : State n :=
  ⟨some label, ({} : Machine).enter (some .auto), fun addr => addr.2.toUInt32⟩

example (len : Nat) : Valid (fun _ => [some len]) #[len] (initial 2 0) := by
  refine ⟨.rfl, Nat.le_refl _, ?_⟩
  change decide ([some len] = [some len]) = true
  simp

example :
    (run (repeatArray 3) (initial 2 0) [true, true, false, false]).map
      (fun out => (out.label, out.heap (0, 2), out.machine.receipts.map Receipt.id)) =
        some (none, 23, [0]) := rfl

/-- A checker that traversed each block once without a backedge obligation would
    miss the second visit's use of a finished resource. -/
def earlyFinish : Graph 1 := fun _ =>
  ⟨.resource (.use 0) (.resource (.finish 0) .ret), .jump 0⟩

example : check earlyFinish (fun _ => [some 3]) = false := rfl
example : (run earlyFinish (initial 1 0) [true]).isSome = true := rfl
example : run earlyFinish (initial 1 0) [true, true] = none := rfl

end Example

end Colang.Control
