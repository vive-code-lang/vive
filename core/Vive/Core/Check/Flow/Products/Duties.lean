-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.Flow.Products.Permissions
import Vive.Core.Check.Flow.Products.Unpack
import Vive.Core.Check.Flow.Sources

/-! Source inspection supplies the construction and extraction duties
    for all four aggregate operations, including their named parents. -/
namespace Vive.Core.Check.Flow.Product
open Typing (Env Roots)
open Result

open Typing (Obligations HasOperands Positioned Protects PositionDuty PositionUse)
open AccessFacts (Reuse)
variable {g : Env} {c : TransferScope} {s : Live} {op : Op} {r : ReadMap}

private theorem attributed (seen : Typing.ActiveOrigins g s) : Typing.Attributed g s := by
  intro i expected found kind root loan
  have same := seen i expected kind root ⟨_,loan,rfl⟩
  exact SlotState.loan.inj (Option.some.inj (loan.symm.trans same))

theorem Matched.duties (h : Matched c g) (schema : Schema g) (reuse : Reuse c g)
    (secure : Protects g) (seen : Typing.ActiveOrigins g s) (one : composite op)
    (types : HasOperands g op) (ran : transfer c pc blocked s op = .ok out) : Obligations g s op := by
  unfold composite at one
  split at one
  · exact h.pack schema types ran
  · exact h.unpack schema reuse secure seen types ran
  · exact h.inject_of_attributed schema (attributed seen) types ran
  · exact h.caseOf schema reuse secure seen types ran
  contradiction

private theorem Schema.move (schema : Schema g) (shape : Typing.Shape g (.move src dst)) :
    Creation.Backed g (.move src dst) := by
  intro o mem
  have named := Option.mem_toList.mp mem
  have owns : (g.ty dst).isLoan = false := by
    rw [shape.2.1]
    have kind := shape.2.2
    cases eq : g.ty src <;> rw [eq] at kind <;> first | rfl | contradiction
  rcases schema.root_shape (Typing.roots_bound named) owns named with ⟨a,rfl⟩ | ⟨a,b,rfl⟩ <;> rfl

private theorem claim (ran : transfer c pc (SlotState.hasLoan s) s (.destination (.claim dst v arg)) = .ok out) :
    Typing.Holds s v true := by
  have duty := AccessFacts.primitive (c:=c) (s:=s) (pc:=pc) (op:=.destination (.claim dst v arg)) rfl
  unfold Ensures at duty
  have query : AccessFacts.Queries c s (.destination (.claim dst v arg)) := duty _ ran
  have seen : s[v]!.present = some true := query.operands.2 _ Typing.claim_addr
  apply (AccessFacts.holds_iff ?_).mpr seen
  by_cases ok : v < s.size
  · exact ok
  rw [getElem!_neg s v ok] at seen
  contradiction

private theorem duty (one : composite op) (checked : Obligations g s op) : PositionDuty g s op := by
  unfold composite at one
  split at one <;> first | exact checked | contradiction

private theorem Matched.positionDuty (h : Matched c g) (schema : Schema g) (reuse : Reuse c g)
    (secure : Protects g) (seen : Positioned g s) (types : HasOperands g (r.operation op))
    (ran : transfer c pc (SlotState.hasLoan s) s op = .ok out)
    (calls : ∀ {n ts args ws}, op = .call n ts args ws → Obligations g s (r.operation op)) :
    PositionDuty g s (r.operation op) := by
  by_cases one : composite op
  · rw [locations r one] at types ⊢
    exact duty one (h.duties schema reuse secure seen.active one types ran)
  cases op with
  | move a b =>
    have cert := Creation.moves (s:=s) (pc:=pc) (blocked:=SlotState.hasLoan s) h.toParents (schema.move types.1)
    unfold Ensures at cert
    exact cert _ ran
  | call => exact calls rfl
  | destination o => cases o <;> first | trivial | exact claim ran
  | host o | object o | protocol o | bank o => cases o <;> trivial
  | _ => first | contradiction | trivial

theorem Matched.positionUse (h : Matched c g) (schema : Schema g) (reuse : Reuse c g)
    (secure : Protects g) (seen : Positioned g s) (types : HasOperands g (r.operation op))
    (ran : transfer c pc (SlotState.hasLoan s) s op = .ok out)
    (calls : ∀ {n ts args ws}, op = .call n ts args ws → Obligations g s (r.operation op)) :
    PositionUse g s (r.operation op) :=
  ⟨fun _ port => h.take ran port,fun _ port => clear reuse types ran port,h.positionDuty schema reuse secure seen types ran calls⟩

end Vive.Core.Check.Flow.Product
