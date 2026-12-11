-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Analysis.Membership.Decide
import Vive.Core.Check.CallAccess
import Vive.Core.IR.PositionViews
import Vive.Core.IR.RecordIndex
import Vive.Core.Typing.Indexed
import Vive.Core.Typing.Environment
import Vive.Core.Typing.Records

/-! Slot types, backing views, and the two declared exit masks. These
    checks use the signature independently of the annotated local edges. -/
namespace Vive.Core.Typing
open Analysis (decideMembers)

attribute [local instance] decideDistinct

def body (q : CheckedProc) := q.decl.nativeLeaf.isNone && !q.decl.isMethod

private def anchor (g : Env) (root : String) (ty : Ty) :=
  (g.caller.slots.find? (·.name == root)).any fun s => s.ty == ty.anchorView

def RootsMatch (g : Env) (s : Slot) : Prop :=
  match s.ty.scopedRoots? g.records with
  | some (.pair a b) => Found s.productRoots? fun ns => anchor g ns.1 a ∧ anchor g ns.2 b
  | some (.single t) => Found s.exactRoot? fun n => anchor g n t
  | none => s.origins.isSome → s.ty.isLoan ∧ !s.live ∧ s.productRoots?.isNone ∧
      (((s.name ∈ g.caller.yes ∨ s.name ∈ g.caller.no) ∧
        ∀ n ∈ s.roots, Found (g.caller.args.find? (·.name == n)) fun parent =>
          s.ty.acceptsLoanOrigin parent.ty ∨ g.caller.regionLender g.record s parent) ∨
       s.localWindow g.caller.args g.caller.locals)

private theorem formal_iff (d : Proc) (n : String) :
    (PositionViews.direct d).formal n ↔ n ∈ d.args.map (·.name) := by
  simp [PositionViews.direct,List.any_eq_true]

private theorem retained_iff (d : Proc) (n : String) :
    (PositionViews.direct d).retained n ↔
      ∃ t ∈ d.args, t.name = n ∧ t.live ∧ n ∈ d.yes ∧ n ∈ d.no := by
  simp [PositionViews.direct,PositionViews.retained,List.any_eq_true,← and_assoc]

-- Formals precede locals, so the first matching slot of a formal name
-- is its first argument even before duplicate names have been rejected.
private def lender (views : PositionViews) (n : String) :=
  if views.formal n then views.slot n else none

private theorem lender_eq (d : Proc) (n : String) :
    d.args.find? (·.name == n) = lender (PositionViews.direct d) n := by
  simp only [lender,PositionViews.direct,Proc.slots,List.find?_append]
  simp only [List.any_eq_true,← List.find?_isSome]
  cases d.args.find? (·.name == n) <;> rfl

private def decideRoots (g : Env) (records : RecordIndex g.records) (views : PositionViews)
    (exact_ : views = PositionViews.direct g.caller) (s : Slot) : Decidable (RootsMatch g s) := by
  have slot (n) : g.caller.slots.find? (·.name == n) = views.slot n := by rw [exact_]; rfl
  have arg (n) : g.caller.args.find? (·.name == n) = lender views n := by rw [exact_,lender_eq]
  letI := decideMembers (keys := g.caller.yes) ⟨views.yes,by rw [exact_]; rfl⟩
  letI := decideMembers (keys := g.caller.no) ⟨views.no,by rw [exact_]; rfl⟩
  unfold RootsMatch anchor Ty.scopedRoots? Env.record
  simp only [slot,arg,← records.lookup_eq]
  split <;> infer_instance

instance : Decidable (RootsMatch g s) :=
  decideRoots g (.direct g.records) (.direct g.caller) rfl s

def Signature (g : Env) : Prop :=
  let d := g.caller
  let args := d.args.map (·.name)
  d.params.Nodup ∧ (g.slots.toList.map (·.name)).Nodup ∧
  (d.keyParams ++ d.orderParams).Nodup ∧ (∀ n ∈ d.keyParams ++ d.orderParams, n ∈ d.params) ∧
  d.yes.Nodup ∧ d.no.Nodup ∧ (∀ name ∈ d.yes ++ d.no, name ∈ args) ∧
  ∀ a ∈ g.slots.toList.zipIdx, let s := a.1
    SlotType g.records d.params s.ty ∧ RootsMatch g s ∧
    (∀ parent ∈ s.placeHome.toList, parent.1 < a.2 ∧
      g.project parent.1 ⟨false,[parent.2]⟩ == some s.ty) ∧
    if a.2 < d.args.length then
      (s.ty.isBorrowed ∧ s.origins.isNone → s.live ∧ s.name ∈ d.yes ∧ s.name ∈ d.no) ∧
      ∀ root ∈ s.roots, ∃ t ∈ d.args, t.name = root ∧ t.live ∧ root ∈ d.yes ∧ root ∈ d.no
    else (s.byteSource.isSome = s.live ∧ (∀ src ∈ s.byteSource.toList, src.admitted d.args ∧ s.ty.isByteView))

private def decideSlotType (records : RecordIndex rs) (ps : List String) (t : Ty) :
    Decidable (SlotType rs ps t) := by
  unfold SlotType
  rw [← records.lookup_eq]
  split <;> infer_instance

/-- Fields and procedure slots consult the same first declaration of each record name. -/
def decideNominal (records : RecordIndex rs) (r : Record) : Decidable (Nominal rs r) := by
  letI := decideSlotType records r.params
  letI : DecidablePred (FieldType rs r) := by
    intro f
    unfold FieldType Record.sameRootField Ty.scopedRoots? Ty.scopeRoot?
    rw [← records.lookup_eq]
    infer_instance
  unfold Nominal
  infer_instance

def decideSignature (g : Env) (records : RecordIndex g.records) : Decidable (Signature g) := by
  unfold Signature
  dsimp only
  generalize g.caller.args.length = arity
  let views := PositionViews.prepare g.caller g.caller.slotCount
  letI := decideMembers (keys := g.caller.yes) ⟨views.yes,rfl⟩
  letI := decideMembers (keys := g.caller.no) ⟨views.no,rfl⟩
  letI : DecidablePred (· ∈ g.caller.args.map (fun s : Slot => s.name)) := fun name =>
    decidable_of_iff (views.formal name) (formal_iff g.caller name)
  letI : DecidablePred (fun n => ∃ t ∈ g.caller.args, t.name = n ∧ t.live ∧ n ∈ g.caller.yes ∧ n ∈ g.caller.no) :=
    fun n => decidable_of_iff (views.retained n) (retained_iff g.caller n)
  letI := decideSlotType records g.caller.params
  letI : DecidablePred (RootsMatch g) := decideRoots g records views rfl
  repeat' first | refine @decideIndexed _ g.slots _ ?_ | refine @instDecidableAnd _ _ inferInstance ?_
  intro pair
  dsimp only
  split <;> infer_instance

instance : Decidable (Signature g) := decideSignature g (.direct g.records)

end Vive.Core.Typing
