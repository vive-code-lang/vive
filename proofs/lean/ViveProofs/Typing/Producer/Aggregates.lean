-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.OperandTypes.Aggregates
import ViveProofs.Typing.Producer.Lifetimes
import Vive.Core.Check.Flow.Products.Transfer
import ViveProofs.Typing.Producer.Creation
import ViveProofs.Typing.Producer.Products

/-! Checking the declaration context of a scoped constructor or
    opening suffices to recover its precise writes from the issuer.
    The role and projection metadata come from declaration admission. -/
namespace ViveProofs.Typing.Producer

open Vive.Core Vive.Core.Typing
open Check.Flow.Product (composite Schema)

def AggregateTypes (g : Env) := Signature g ∧ ∀ r ∈ g.records, Nominal g.records r

instance : Decidable (AggregateTypes g) := by unfold AggregateTypes; infer_instance

theorem Links.schema (h : Links p q c) (types : AggregateTypes (env p q.decl plan)) : Schema (env p q.decl plan) :=
  ⟨types.1,types.2,h.anchors⟩

def AggregateSite (g : Env) (op : Op) := ¬Unrooted g.caller → composite op → AggregateTypes g ∧ HasOperands g op

/-- A region leaf supplies a loan rule. Other native implementations can
    be erased without changing their signatures. -/
def header (d : Proc) : Proc :=
  { d with isPrivate := false, nativeLeaf := if d.isRegion then d.nativeLeaf else none }

/-- Product and sum operands resolve from this declaration and
    its nominal scope. No callee or call plan participates. -/
def localRegistry (g : Env) : Env :=
  {g with caller := header g.caller, callee := fun _ => none, withoutErr := fun _ => false, plan := {}}

theorem localSignature (g : Env) : Signature (localRegistry g) = Signature g := by
  have same : (header g.caller).isRegion = g.caller.isRegion := by
    unfold header
    split
    · rfl
    · exact (Bool.eq_false_iff.mpr (by assumption)).symm
  simp only [Signature,RootsMatch,Proc.regionLender,localRegistry,same]
  rfl

def AggregateBody (g : Env) (code : Array Instr) :=
  Unrooted g.caller ∨ Every code (fun op => !composite op) ∨ AggregateTypes g

instance : Decidable (AggregateBody g code) := by unfold AggregateBody; infer_instance

theorem AggregateBody.site (ok : AggregateBody g code) {pc : Nat} (hit : code[pc]? = some (.step op y n))
    (known : ResolvedCode g code) : AggregateSite g op := by
  intro rooted grouped
  rcases ok.resolve_left rooted with no | types
  · have bad := no _ _ _ _ hit
    simp [grouped] at bad
  refine ⟨types,?_⟩
  rcases (known hit).resolved with operands_ | pending
  · exact operands_
  unfold composite at grouped
  split at grouped <;> contradiction

theorem types_of_resolved (typed : Resolved p root plan) (mem : q ∈ p.procs) : AggregateTypes (env p q.decl plan) := by
  refine ⟨signature_of_resolved typed mem,?_⟩
  obtain ⟨labels,n,h⟩ := typed
  exact h.typed.fields

theorem aggregate_of_resolved {pc : Nat} (typed : Resolved p root plan) (mem : q ∈ p.procs) (impl : body q)
    (principal : PrincipalAssignment (env p q.decl plan) q.code a)
    (atPC : a pc = some s) (ins : q.code[pc]? = some (.step op y n)) : AggregateSite (env p q.decl plan) op := by
  intro _ _
  obtain ⟨_,local_⟩ := local_of_resolved typed mem impl principal atPC ins
  cases local_ with | step types _ => exact ⟨types_of_resolved typed mem,types⟩

theorem stationary_composite (h : composite op) : Stationary d op := by
  left
  unfold composite at h
  split at h <;> first | contradiction | rfl

theorem Issued.compose (made : Issued q c t) (links : Links p q c) (names : Names q.decl) (r : ReadMap)
    (registry : AggregateTypes (env p q.decl plan)) (one : composite (r.operation op))
    (types : HasOperands (env p q.decl plan) (r.operation op))
    (pt : Point) (row : Check.Flow.Payload)
    (ran : Check.transfer c.scope pc held (Check.Flow.promote c (.step op y n) row).live op = .ok (a,b)) :
    a = (advance (env p q.decl plan) {pt with frame := row.live} (r.operation op) true).frame ∧
    b = (advance (env p q.decl plan) {pt with frame := row.live} (r.operation op) false).frame := by
  have stable := stationary_composite (d:=q.decl) one
  rw [Check.Flow.Product.mapped] at one
  have local_ : Plain.localOp op := by unfold composite at one; split at one <;> first | contradiction | rfl
  rw [stable.promoted made] at ran
  simp only [advance,stable.retired]
  rw [Check.Flow.Product.locations r one] at types ⊢
  rw [Plain.failure local_]
  have produced := (made.aggregates names links.records).output (links.schema registry) links.roles one types ran
  exact Prod.mk.inj produced.1

end ViveProofs.Typing.Producer
