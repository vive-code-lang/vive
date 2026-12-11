-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.Anchors
import Vive.Core.Check.Flow.Products.Registry
import Vive.Core.Typing.Positions.Step

/-! At every reached typed instruction each live position retains all
    of its declared descriptors. Named roots occupy their own homes. -/
namespace Vive.Core.Check.Flow.Product
open Typing (Env Roots)
open Result

theorem Schema.openFields (schema : Schema g) (roles : Typing.PairRoles g.records) (types : Typing.HasOperands g op) :
    Typing.OpenFields g op := by
  unfold Typing.OpenFields
  split
  · exact schema.direct_unpack roles types
  · exact schema.direct_case roles types
  trivial

end Vive.Core.Check.Flow.Product

namespace Vive.Core.Typing

theorem WellTyped.positionScope (typed : WellTyped p root n) (mem : q ∈ p.procs) :
    PositionScope (env p q.decl n.plan) :=
  ⟨(typed.atProc _ mem).1.1,rfl,typed.fields,fun _ => protected_loan typed mem⟩

theorem WellTyped.positioned (typed : WellTyped p root n) (anchors : ∀ r ∈ p.records, Anchors r)
    (roles : PairRoles p.records) (path : Reached p root n q pc) (homes : DescriptorHomes (env p q.decl n.plan)) :
    Positioned (env p q.decl n.plan) ((n.point q.decl.name pc).getD default).frame := by
  refine typed.invariant (contract := fun g f => DescriptorHomes g → Positioned g f) ?_ ?_ ?_ path homes
  · intro _ mem _ _
    exact (typed.positionScope mem).signature.positioned rfl
  · intro _ mem _ a b old fit loc
    have ctx := typed.positionScope mem
    exact (old loc).weaken ctx.signature ctx.layout ctx.protects fit
  intro body_ at_ op y z prior fetch g f established ok loc
  obtain ⟨mem,_,_,pt,point,_,ins,here,_,kind,_⟩ := reachable_typed typed prior
  cases Option.some.inj (here.symm.trans fetch)
  cases kind with
  | step ty read =>
    have ctx := typed.positionScope mem
    have schema : Check.Flow.Product.Schema g := ⟨ctx.signature,ctx.nominals,anchors⟩
    have seen : f = pt.frame := congrArg (fun v => (v.getD default).frame) point
    rw [←seen] at read
    exact (established loc).retire.result ctx (typed.headers.atOp op) loc ty read (schema.openFields roles ty) (typed.noScopedCopies prior fetch)

end Vive.Core.Typing

namespace Vive.Core

private theorem prepared_roles (verified : Admission.prepareBindings input recheck imports memo excluded = .ok unit) :
    Typing.PairRoles unit.checked.records := by
  obtain ⟨_,_,_,_,checked⟩ := Admission.prepared_records verified
  exact Check.declaration_roles checked

theorem check_positioned (compiled : check input = .ok p) (typed : Typing.WellTyped p root n)
    (path : Typing.Reached p root n q pc) (homes : Typing.DescriptorHomes (Typing.env p q.decl n.plan)) :
    Typing.Positioned (Typing.env p q.decl n.plan) ((n.point q.decl.name pc).getD default).frame := by
  obtain ⟨_,verified,rfl⟩ := check_prepared compiled
  exact typed.positioned (fun _ hit => Admission.anchors verified hit) (prepared_roles verified) path homes

theorem KeyLower.ConcreteImage.recheck_positioned {image : KeyLower.ConcreteImage} (compiled : image.recheck = .ok p)
    (typed : Typing.WellTyped p root n) (path : Typing.Reached p root n q pc)
    (homes : Typing.DescriptorHomes (Typing.env p q.decl n.plan)) :
    Typing.Positioned (Typing.env p q.decl n.plan) ((n.point q.decl.name pc).getD default).frame := by
  obtain ⟨_,verified,rfl⟩ := image.recheck_prepared compiled
  exact typed.positioned (fun _ hit => Admission.anchors verified hit) (prepared_roles verified) path homes

end Vive.Core
