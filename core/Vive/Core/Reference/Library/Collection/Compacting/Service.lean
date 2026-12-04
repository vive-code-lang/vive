-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Collection.Costed
import Vive.Core.Reference.Library.Collection.Compacting.Finish

/-! A closing caller names the finished buffer in its public
    result. Recover the corresponding symbolic cursor, then
    compose the selected finish loop at its unread-length budget. -/
namespace Vive.Core.Reference.Library.Collection

namespace Compacting

open Adapter (Pattern)
mutual
private def input? : Term → Option Term
  | .atom (.removed .closeCursor s ..) => some (.atom s)
  | .record vs => fields? vs
  | _ => none
private def fields? : Adapter.Fields Scalar Object → Option Term
  | .nil => none
  | .cons v vs => input? v <|> fields? vs
end
def cursor? (o : Outcome) := o.fields.findSome? (fun t => t.bind input?)
def charge (c : Contract) (r : Input) := ((cursor? (c.answer r)).map (fun s => work s r)).getD 0
def spec (c : Contract) (r : Input) := Costed.spec (charge c) c r
variable {c : Contract} {b : Branch c}
abbrev scope (b : Branch c) := Costed.env (charge c) b
def layout (m : Nat) (v : Term) : Pattern Scalar Term := ⟨frame [some v,none],true,frame [none,ready v],m⟩
def call (m : Nat) (v : Term) (x : Given b) := request v x.val ((scope b x).memory m)
private theorem bound (src : cursor? b.out=some v) (x : Given b) : (finish (call m v x)).units≤(scope b x).units := by
  change work v x.val≤charge c x.val
  have eq : c.answer x.val=b.out := (Adapter.Diagram.outcome ..).symm.trans (congrArg Adapter.Diagram.Leaf.out x.property)
  simp [charge,eq,src]
private theorem meaning (typed : Mutation.shape (capture v)=some .compact) (x : Given b) :
    finish (call m v x)=Delegate.packet (scope b x) m (layout m v) (finish (call m v x)).units := by
  have ⟨a,z⟩ := inputs typed x.val ((scope b x).memory m)
  have before : (scope b x).slots (frame [v,none])=#[some (state (call m v x)),none] := by
    rw [show state (call m v x)=value x.val v from a]
    exact render x.val b.out [v,none]
  have after : (scope b x).slots (frame [none,ready v])=#[none,some (result (call m v x))] := by
    rw [show result (call m v x)=value x.val (ready v) from z]
    exact render x.val b.out [none,ready v]
  simp only [Delegate.packet,layout,Adapter.Pattern.eval,before,after]; rfl
def service [DecidableEq Instr] (p : Checked) (c : Contract) : Costed.Service (charge c) c p := fun b proc slots m =>
  match h : cursor? b.out with
  | none => none
  | some src =>
    if typed : Mutation.shape (capture src)=some .compact then
      Delegate.service m (layout m src) (call m src) (bound h) (meaning typed) (read? p) proc slots m
    else none
def certify? [DecidableEq Instr] (c : Contract) (p : Checked) (q : CheckedProc) : Option (Adapter.Implementation (spec c) p q) :=
  (Costed.cases_ (service p c)).certify? q
def lift? [DecidableEq Instr] (c : Contract) (encode : I → Input) (out : I → Adapter.Call)
    (agree : ∀ x,spec c (encode x)=out x) (full : ∀ x,Reachable.full (out x)) (p : Checked) :=
  Costed.lift? (service p c) encode out agree full
end Compacting

end Vive.Core.Reference.Library.Collection
