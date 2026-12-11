-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.OperandTypes.Dispatch
import Vive.Core.Check.SparseOps
import Vive.Core.IR.FieldLookup.Proof
import Vive.Core.Check.Nominals

namespace Vive.Core.Check.OperandScope
open Result

/-- A declared ticket resolves to the same lender in the visible
    signature, even if unrelated value inputs have private copies. -/
def RootNames (d : OperandScope) (g : Typing.Env) :=
  ∀ {n i j}, d.index n = .ok i → (d.slot j).exactRoot? = some n → (g.slot j).exactRoot? = some (g.slot i).name

theorem Matched.slotElem (m : Matched d g) : Ensures (fun t => g.ty i = .slots t) (slotsElem d i) := by
  unfold slotsElem
  simp only [m.ty]
  split
  · apply (ensures_pure _).mpr; assumption
  exact ensures_throw _

theorem Matched.destination (m : Matched d g) (tickets : RootNames d g) :
    Ensures (fun (v,j,t) => v < g.slots.size ∧ j < g.slots.size ∧ g.ty j = .destination t ∧ Typing.Ticket g j v)
      (d.destination view claim) := by
  unfold Ensures
  intro tuple checked_
  obtain ⟨v,src,more⟩ := bind_ok checked_
  split at more <;> try contradiction
  rename_i t ty
  obtain ⟨j,dst,done⟩ := bind_ok more
  split at done <;> try contradiction
  rename_i valid
  simp only [pure_bind] at done
  cases Except.ok.inj done
  obtain ⟨small,named⟩ := m.index src
  obtain ⟨bound,typed_⟩ := m.typed dst
  have got := eq_of_beq valid
  rw [named] at got
  refine ⟨small,bound,typed_,?_,tickets src got,?_⟩
  · rw [typed_]
  rw [typed_,←m.ty,ty]; rfl

private theorem member_type {g : Typing.Env} {k : Nat} (same : SameLookup records g.records)
    (known : findDecl? records Record.name n = some r)
    (valid : (r.canOpenAt g.caller.layoutSite ∧ r.isHostOwned = false) ∧ r.cases = [])
    (hit : r.fieldType? args field = some (k,t)) :
    ((g.fields (.named n args)).bind (fun xs => xs[k]?)) = some t := by
  rw [Record.fieldType?_zipIdx] at hit
  obtain ⟨⟨f,_⟩,selected,eq⟩ := Option.map_eq_some'.mp hit
  cases eq
  have cell := List.mem_zipIdx_iff_getElem?.mp (List.mem_of_find?_eq_some selected)
  rw [same] at known
  simp [Typing.Env.fields,Typing.Env.record,known,valid.1.1,valid.2,cell,guard,Option.bind]

theorem Matched.sparse (m : Matched d g) (tickets : RootNames d g) (origin : d.decl.layoutSite = g.caller.layoutSite)
    (found : SameLookup records g.records) : Ensures (Typing.HasOperands g) (resolveSparseOp records d words) := by
  opcodeCases resolveSparseOp
  all_goals typedReads m
    (OperandScope.destination => apply through (m.destination tickets); rintro ⟨_,_,_⟩ ⟨_,_,_,_⟩)
    (Check.slotsElem => apply through m.slotElem; intro _ _)
    (expectTy => apply through m.checksType; intro _ _)
  all_goals operandShape
  all_goals try dsimp only [Typing.Shape]
  all_goals try simp_all [Typing.Destination,m.ty]
  all_goals repeat' first | assumption | rfl | constructor
  exact member_type found (by assumption) (by assumption) (by assumption)

end Vive.Core.Check.OperandScope
