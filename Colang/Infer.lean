import Colang.Control

/-!
Infer entry contexts for cyclic graphs from the formal arguments at one entry
point. Each label has either no proposed context or one exact slot shape. A
worklist discovers shapes. An independent certificate check validates the
proposal, including memory calls, terminal obligations, and successor coverage.

For an accepted graph, discovery pops each reachable label once and offers each
reachable label-to-label edge once. Verification scans all n label entries and
revisits each reachable body once. Thus Resource.checkOp runs twice per reachable
resource instruction and Call.admits once per reachable native call. Slot lookups,
context equality, and span checks have their own costs. None depend on loop trips.
-/
namespace Colang.Infer

open Control (Graph Entries State Valid Certified)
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

private def offer (w : Work n) (l : Fin n) (ctx : Context) : Except (Error n) (Work n) :=
  match w.table[l] with
  | none => .ok ⟨w.table.set l (some ctx), (l, ctx) :: w.pending⟩
  | some old => if old = ctx then .ok w else .error (.join l old ctx)

/-- Each fresh label is recorded before it is queued, so at most n pops are
    needed. Only proposed entries are considered by the subsequent validator. -/
private def discover (g : Graph n) : Nat → Work n → Except (Error n) (Table n)
  | 0, w => .ok w.table
  | fuel + 1, w => match w.pending with
    | [] => .ok w.table
    | (l, ctx) :: rest => do
      let block := g l
      let some out := residual ctx block.body | throw (.resource l)
      let w := { w with pending := rest }
      let next ← match block.tail with
        | .done => pure w
        | .jump k => offer w k out
        | .branch left right => do offer (← offer w left out) right out
      discover g fuel next

private def contexts (t : Table n) : Entries n := fun l => t[l].getD []

private def known (t : Table n) : Option (Fin n) → Bool
  | none => true
  | some l => t[l].isSome

/-- Unknown labels need no entry typing. Coverage prevents control from reaching
    an unknown label, even when its default entry would happen to equal the exit. -/
def verify (g : Graph n) (entry : Fin n) (args : Context) (t : Table n) : Bool :=
  decide (t[entry] = some args ∧ ∀ l, known t (some l) = true →
    Client.checkTo ((g l).tail.post (contexts t)) (contexts t l) (g l).body = true ∧
    known t ((g l).tail.target true) = true ∧ known t ((g l).tail.target false) = true)

def infer (g : Graph n) (entry : Fin n) (args : Context) : Except (Error n) (Table n) := do
  let initial := (Vector.replicate n none).set entry (some args)
  let t ← discover g n ⟨initial, [(entry, args)]⟩
  if verify g entry args t then return t else throw .invalidCertificate

/-- Safety depends only on the small certificate check. It holds even if a
    different inference algorithm supplied the table. -/
theorem verified_safe (ok : verify g entry args t = true)
    (good : Resource.Accounted m) (backing : m.nextId ≤ sizes.size)
    (signature : Client.describe m sizes = args) (h : Kernel.Heap) (choices : List Bool) :
    ∃ out, Certified g sizes ⟨some entry, m, h⟩ choices out ∧
      (out.label = none → (out.machine.receipts.map Resource.Receipt.id).Perm (List.range m.nextId)) := by
  obtain ⟨first, valid⟩ := of_decide_eq_true ok
  have start : Valid (contexts t) sizes ⟨some entry, m, h⟩ :=
    ⟨good, backing, by simp [Control.atTarget, contexts, first, signature]⟩
  obtain ⟨out, trace, inv, ids⟩ := Control.reachable_prefixes g (contexts t) (fun l => known t l = true)
    (fun l reachable => (valid l reachable).1)
    (fun l reachable c => by cases c; exact (valid l reachable).2.2; exact (valid l reachable).2.1)
    _ start (by simp [known, first]) choices
  refine ⟨out, trace, fun halt => ?_⟩
  have empty : (Client.describe out.machine sizes).all Option.isNone = true := by
    simpa [halt, Control.atTarget] using inv.context
  simpa [ids] using Client.closed_receipts inv.owned empty

theorem infer_verified (found : infer g entry args = .ok t) : verify g entry args t = true := by
  simp only [infer, Bind.bind, Except.bind] at found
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

/-- Both incoming states have two owners but their capacities are exchanged.
    The common successor can legally finish them in either order. Equal-shape
    inference cannot express the capacity-insensitive entry invariant. -/
private def mixed : Graph 3 := fun l =>
  if l = 0 then ⟨.ret, .branch 1 2⟩
  else if l = 1 then
    ⟨.resource (.move 0 2) (.resource (.move 1 0) (.resource (.move 2 1) .ret)), .jump 2⟩
  else ⟨.resource (.finish 0) (.resource (.finish 1) .ret), .done⟩

example : infer mixed 0 [some 1, some 8, none] =
    .error (.join 2 [some 1, some 8, none] [some 8, some 1, none]) := rfl

private def pairOwners : Resource.Machine :=
  { slots := [some ⟨0, .auto⟩, some ⟨1, .auto⟩, none], nextId := 2 }

-- The first choice is the only effective branch. Each path terminates, with a
-- receipt for both identities, even though the worklist declined their join.
example (x y z : Bool) :
    (Control.run mixed ⟨some 0, pairOwners, fun _ => 0⟩ [x, y, z]).map
      (fun out => (out.label, out.machine.receipts.map Resource.Receipt.id)) =
      some (none, if x then [0, 1] else [1, 0]) := by cases x <;> rfl

-- An orphaned bad block is never checked or admitted as an entry point.
private def orphan : Graph 2 := fun l =>
  if l = 0 then ⟨.ret, .done⟩ else ⟨.resource (.use 0) .ret, .done⟩

example : (infer orphan 0 []).toOption.map (fun t => t.toArray.toList) = some [some [], none] := rfl

end Examples

end Colang.Infer
