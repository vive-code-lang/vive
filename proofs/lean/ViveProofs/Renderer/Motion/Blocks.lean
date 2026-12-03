-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Motion.Recall
import ViveProofs.Renderer.Motion.Carry
import ViveProofs.Renderer.Scope.Actions
import ViveProofs.Renderer.Control.Fragments

/-! A matched ordinary block performs a visible transfer or call, or
    returns. On either path a copied load is interpreted through the
    equation established by its reached declaration. -/
namespace ViveProofs.Renderer.Motion
open Vive.C.Scalar Vive.C.Scalar.Motion
variable {v : Scoped.View} {s : Store} {p : Plan} {f g : Fragment}

def position (p : Plan) (v : Scoped.View) (cur : Exit) := p.layout.exit (Scoped.transferred v cur)

inductive Flow (p : Plan) (v : Scoped.View) : Option Exit → Option Exit → Prop where
  | missing : Flow p v none none
  | next (ok : Live p out.label v.inner out.store) :
      Flow p v (some out) (some (position p v out))

inductive Blocks (p : Plan) (v : Scoped.View) (s : Store) : Block → Block → Prop where
  | ret : Blocks p v s (.ret flag) (.ret flag)
  | call (valid : v.Args site.args) (kept : Receipt p site v.inner s) :
      Blocks p v s (.call site) (.call (p.layout.call site))
  | transfer {f g : Fragment} (pair : Flow p v (f.exec v.inner s) (g.exec v.outer (v.cut s))) :
      Blocks p v s (.transfer f) (.transfer g)

theorem aligns (same : Align p h c pc raw dest) (typed : Peeling.Declared h s)
    (ready : Live p pc h.address s) :
    Blocks p (Scoped.frame h c) s raw dest := by
  obtain ⟨eq,allowed,retained⟩ := same
  cases raw <;> cases dest <;> try contradiction
  case ret.ret =>
    cases Block.ret.inj eq
    exact .ret
  case call.call site other =>
    have matched : p.layout.call site = other := Block.call.inj eq
    cases matched
    exact .call allowed (lends retained ready)
  case transfer.transfer f g =>
    let tested := (p.need pc).checked (.transfer g) (Vive.C.Scalar.Ordered.restoreTest (p.time pc) f)
    have layout : p.layout.body ((p.need pc).body (wanted (.transfer g)) tested) = (Control.Layout.mapped id).body g := Block.transfer.inj eq
    change (Scoped.frame h c).Contains (.transfer ((p.need pc).body (wanted (.transfer g)) tested)) at allowed
    have sameTest : tested.exec (Scoped.frame h c).inner s = f.exec (Scoped.frame h c).inner s :=
      (fixed_test ready.ready.2).trans (Ordered.same ready.time)
    apply Blocks.transfer
    rw [Control.translated layout,Scoped.flow allowed,body (a := (Scoped.frame h c).inner) ready.ready.2,sameTest]
    cases got : f.exec (Scoped.frame h c).inner s with
    | none => exact .missing
    | some e => exact .next (reaches typed retained ready got)

end ViveProofs.Renderer.Motion
