import Colang.Control
import Colang.Capacity

/-!
Infer entry contexts for cyclic graphs from the formal arguments at one entry
point. The worklist tracks exact occupancy and a minimum guaranteed capacity in
words per live slot. The certificate validates those guarantees against the body
and every edge. A weakened join schedules the block again. Source checks run on
the final table; the number of executed loop trips never enters inference.

The equality-only variant is retained as a reference for the capacity-swap test.
-/
namespace Colang.Infer

open Control (Graph State Certified)
open Client (Code Context)

abbrev Table (n : Nat) := Vector (Option Context) n

inductive Error (n : Nat) where
  | resource (label : Fin n)
  | join (label : Fin n) (recorded incoming : Context)
  | invalidCertificate
  deriving DecidableEq, Repr

/-- Native array calls preserve slot ownership. Their size and alias requirements
    are checked once on the completed certificate. -/
private def residual (ctx : Context) : Code → Option Context
  | .ret => some ctx
  | .resource op next => (Resource.checkOp op ctx).bind (residual · next)
  | .loop _ _ next => residual ctx next

private structure Work (n : Nat) where
  table : Table n
  pending : List (Fin n × Context)

private abbrev Merge := Context → Context → Option Context

private def offer (merge : Merge) (w : Work n) (l : Fin n) (ctx : Context) : Except (Error n) (Work n) := do
  let record := fun lower => (⟨w.table.set l (some lower), (l, lower) :: w.pending⟩ : Work n)
  match w.table[l] with
  | none => return record ctx
  | some old =>
    if old = ctx then return w
    let some lower := merge old ctx | throw (.join l old ctx)
    if old = lower then return w else return record lower

private def discover (merge : Merge) (g : Graph n) : Nat → Work n → Except (Error n) (Table n)
  | 0, w => .ok w.table
  | fuel + 1, w => match w.pending with
    | [] => .ok w.table
    | (l, ctx) :: rest => do
      let block := g l
      let some out := residual ctx block.body | throw (.resource l)
      let w := { w with pending := rest }
      let next ← match block.tail with
        | .done => pure w
        | .jump k => offer merge w k out
        | .branch left right => do offer merge (← offer merge w left out) right out
      discover merge g fuel next

private def target (t : Table n) : Option (Fin n) → Context → Bool
  | none, ctx => ctx.all Option.isNone
  | some l, ctx => t[l].any (Capacity.below · ctx)

private def post (t : Table n) (tail : Control.Tail n) (ctx : Context) : Bool :=
  tail.allTargets (fun dst => target t dst ctx)

private theorem target_mono {a b : Context} (dst : Option (Fin n)) (le : Capacity.below a b = true)
    (good : target t dst a = true) : target t dst b = true := by
  cases dst with
  | none => exact Capacity.empty_mono le good
  | some l =>
    cases lookup : t[l] with
    | none => simp [target, lookup] at good
    | some v =>
      simpa [target, lookup] using Capacity.below_trans (by simpa [target, lookup] using good : Capacity.below v a = true) le

private theorem post_mono (t : Table n) (tail : Control.Tail n) (le : Capacity.below a b = true)
    (good : post t tail a = true) : post t tail b = true := by
  cases tail with
  | done => exact target_mono (t := t) none le good
  | jump l => exact target_mono (some l) le good
  | branch l r =>
    have arms := Bool.and_eq_true_iff.mp good
    exact Bool.and_eq_true_iff.mpr ⟨target_mono (some l) le arms.1, target_mono (some r) le arms.2⟩

def verify (g : Graph n) (entry : Fin n) (args : Context) (t : Table n) : Bool :=
  target t (some entry) args && decide (∀ l : Fin n, t[l].all (fun low =>
    Client.checkTo (post t (g l).tail) low (g l).body) = true)

private def inferWith (merge : Merge) (budget : Nat) (g : Graph n) (entry : Fin n) (args : Context) :
    Except (Error n) (Table n) := do
  let initial := (Vector.replicate n none).set entry (some args)
  let t ← discover merge g budget ⟨initial, [(entry, args)]⟩
  if verify g entry args t then return t else throw .invalidCertificate

/-- With s formal slots there are at most s distinct input capacities. Copies
    of bounds across edges and pointwise minimum introduce no other capacities.
    Each block is scheduled once on discovery, then at most s*(s-1) times on
    strict decreases. Vacancies at a discovered entry never change. -/
def infer (g : Graph n) (entry : Fin n) (args : Context) : Except (Error n) (Table n) :=
  let s := args.length
  inferWith Capacity.meet (n * (1 + s * (s - 1))) g entry args

def inferExact (g : Graph n) (entry : Fin n) (args : Context) : Except (Error n) (Table n) :=
  inferWith (fun _ _ => none) n g entry args

private structure Admitted (t : Table n) (sizes : Memory.Layout) (s : State n) : Prop where
  owned : Resource.Accounted s.machine
  backing : s.machine.nextId ≤ sizes.size
  matchEntry : target t s.label (Client.describe s.machine sizes) = true

/-- Safety depends only on the small certificate check. It holds even if a
    different inference algorithm supplied the table. -/
theorem verified_safe (ok : verify g entry args t = true)
    (good : Resource.Accounted m) (backing : m.nextId ≤ sizes.size)
    (signature : Client.describe m sizes = args) (h : Kernel.Heap) (choices : List Bool) :
    ∃ out, Certified g sizes ⟨some entry, m, h⟩ choices out ∧
      (out.label = none → (out.machine.receipts.map Resource.Receipt.id).Perm (List.range m.nextId)) := by
  obtain ⟨first, tableOK⟩ := Bool.and_eq_true_iff.mp ok
  have checked := of_decide_eq_true tableOK
  have start : Admitted t sizes ⟨some entry, m, h⟩ := ⟨good, backing, signature ▸ first⟩
  have step : ∀ l m h c, Admitted t sizes ⟨some l, m, h⟩ →
      ∃ m' h', Client.SafeRun sizes (g l).body m h m' h' ∧
        Admitted t sizes ⟨(g l).tail.target c, m', h'⟩ ∧ m'.nextId = m.nextId := by
    intro l m h c adm
    have fits := adm.matchEntry
    cases atLabel : t[l] with
    | none => simp [target, atLabel] at fits
    | some low =>
      have le : Capacity.below low (Client.describe m sizes) = true := by simpa [target, atLabel] using fits
      have verified := Capacity.checkTo_mono (g l).body (post t (g l).tail)
        (post_mono t (g l).tail) le (by simpa [atLabel] using checked l)
      obtain ⟨m', h', safe, owned, ids, passed⟩ :=
        Client.checkTo_sound (g l).body m h sizes _ adm.owned adm.backing verified
      exact ⟨m', h', safe, ⟨owned, ids ▸ adm.backing, (g l).tail.target_ok c passed⟩, ids⟩
  obtain ⟨out, trace, inv, ids⟩ := Control.prefixes_of_steps g (Admitted t sizes) step _ start choices
  refine ⟨out, trace, fun halt => ?_⟩
  have empty : (Client.describe out.machine sizes).all Option.isNone = true := by
    simpa [halt, target] using inv.matchEntry
  simpa [ids] using Client.closed_receipts inv.owned empty

theorem infer_verified (found : infer g entry args = .ok t) : verify g entry args t = true := by
  simp only [infer, inferWith, Bind.bind, Except.bind] at found
  split at found
  · contradiction
  · split at found
    · cases found
      assumption
    · contradiction

/-- The raw graph consults none of the inferred contexts. Every successful
    inference protects all subsequent finite branch traces from that entry. -/
theorem infer_safe (found : infer g entry args = .ok t)
    (good : Resource.Accounted m) (backing : m.nextId ≤ sizes.size)
    (signature : Client.describe m sizes = args) (h : Kernel.Heap) (choices : List Bool) :
    ∃ out, Control.run g ⟨some entry, m, h⟩ choices = some out ∧
      Certified g sizes ⟨some entry, m, h⟩ choices out ∧
      (out.label = none → (out.machine.receipts.map Resource.Receipt.id).Perm (List.range m.nextId)) := by
  obtain ⟨out, trace, settled⟩ := verified_safe (infer_verified found) good backing signature h choices
  exact ⟨out, trace.exec, trace, settled⟩

namespace Examples

-- These functions take the formal arguments and an entry point. No loop or
-- join requires the programmer to annotate its expected context.
example : (infer (Control.Example.repeatArray 8) 0 [some 8]).toOption.map (fun t => t.toArray.toList) =
    some [some [some 8], some [some 8]] := rfl

example : infer Control.Example.earlyFinish 0 [some 8] =
    .error (.join 0 [some 8] [none]) := rfl

/-- The direct path reaches labels 2 and 3 before the path through label 1
    swaps its live owners. The second arrival must weaken both entries. -/
private def mixed (writeWords : Nat) : Graph 4 := fun l =>
  if l = 0 then ⟨.ret, .branch 1 2⟩
  else if l = 1 then
    ⟨.resource (.move 0 2) (.resource (.move 1 0) (.resource (.move 2 1) .ret)), .jump 2⟩
  else if l = 2 then ⟨.ret, .jump 3⟩
  else
    let a : Call.Args 0 1 := ⟨⟨1, 0, writeWords⟩, Fin.elim0, fun _ => 7⟩
    ⟨.loop a (.arg 0) (.resource (.finish 0) (.resource (.finish 1) .ret)), .done⟩

private def inputs : Context := [some 1, some 8, none]
private def common : Context := [some 1, some 1, none]

example : inferExact (mixed 1) 0 inputs = .error (.join 2 inputs [some 8, some 1, none]) := rfl
example : (infer (mixed 1) 0 inputs).toOption.map (fun t => t.toArray.toList) =
    some [some inputs, some inputs, some common, some common] := rfl
example : infer (mixed 2) 0 inputs = .error .invalidCertificate := rfl

private def pairOwners : Resource.Machine :=
  { slots := [some ⟨0, .auto⟩, some ⟨1, .auto⟩, none], nextId := 2 }

example : Resource.Accounted pairOwners ∧ Client.describe pairOwners #[1, 8] = inputs := ⟨.rfl, rfl⟩

example (x y z w : Bool) :
    (Control.run (mixed 1) ⟨some 0, pairOwners, fun addr => addr.1.toUInt32⟩ [x, y, z, w]).map
      (fun out => (out.label, out.heap (0, 0), out.heap (1, 0), out.machine.receipts.map Resource.Receipt.id)) =
      some (none, if x then (7, 1, [0, 1]) else (0, 7, [1, 0])) := by cases x <;> rfl

-- Allocation zero has capacity one. On the swap path the rejected program's
-- second erased store really writes outside that allocation.
example : (Control.run (mixed 2) ⟨some 0, pairOwners, fun _ => 0⟩ [true, true, true, true]).map
    (fun out => out.heap (0, 1)) = some 7 ∧
    Memory.step? #[1, 8] (fun _ => 0) ⟨(0, 1), .store 7⟩ = none := ⟨rfl, rfl⟩

-- An orphaned bad block is never checked or admitted as an entry point.
private def orphan : Graph 2 := fun l =>
  if l = 0 then ⟨.ret, .done⟩ else ⟨.resource (.use 0) .ret, .done⟩

example : (infer orphan 0 []).toOption.map (fun t => t.toArray.toList) = some [some [], none] := rfl

end Examples

end Colang.Infer
