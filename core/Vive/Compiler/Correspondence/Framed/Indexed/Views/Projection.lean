-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.PostedActions
import Vive.Compiler.Correspondence.Framed.Indexed.Progress
import Vive.Compiler.Correspondence.Framed.Indexed.Views.Backing
import Vive.Core.Reference.ObjectCodec.Observed

/-! Recover the whole decoded parent at the successful projection
    that supplies the descriptor at the next access. -/
namespace Vive.Compiler.Correspondence.Framed.Indexed.Views
open Core Reference ObjectCodec
open Frame.Order (Event Performs EffectOf Increasing)
open Frame.Order.Serial (Visit Entry Stack Joint)
open Interleaving (valid)
open Interleaving.Objects (scale)
local instance : ByteOrigin.Measure := ByteOrigin.Measure.bytes

variable {σ : Type} {p : Frame.Order.Program} {policy : RunPolicy} {oracle : Provider.Oracle σ}
  {worker root : Entry σ} {slots : Slots} {pr : ObjectShape.Projection}

private theorem observed (curr : ObjectCodec.Current g ⟨q,pc,slots⟩ m)
    (hit : q.code[pc]? = some (.step (.object (.project dst src ix pr)) y n))
    (width : dst < q.decl.slots.length)
    (performed : Performs g q.decl policy slots (.object (.project dst src ix pr)) e accepted out)
    (effect : EffectOf g policy oracle e m h mem host) (ok : accepted = true) :
    ∃ parent index row, readByteView slots src = .ok parent ∧ readArg slots ix = .ok index ∧
      aligned pr.parent ∧ valid m (scale parent pr.parent.layout.size) ∧ ValueAt pr.parent m parent index.toNat row ∧
      readByteView out dst = .ok (projection pr parent index.toNat) ∧ mem = m := by
  cases performed with
  | denied _ => contradiction
  | scheduled _ => cases effect
  | primitive raw =>
    cases effect
    obtain ⟨v,i,carrier,pos,got⟩ := curr.observedProject hit raw
    rcases got with ⟨x,value,rfl⟩ | ⟨_,rfl⟩
    · have bound : dst < slots.size := by rw [curr.backed.width]; exact width
      refine ⟨v,i,x,carrier,pos,(curr.declared hit).1,curr.parentRegion hit carrier,value,?_,rfl⟩
      simp [readByteView,liveAt,Array.set!_eq_setIfInBounds,bound,pure,Except.pure,bind,Except.bind]
    · contradiction

structure Materialized (src : Nat) (ix : Arg) (pr : ObjectShape.Projection) (at_ : Visit σ)
    (parent : ByteView) (index : UInt64) (row : Reference.Value) : Prop where
  carrier : readByteView at_.slots src = .ok parent
  pos : readArg at_.slots ix = .ok index
  layout : aligned pr.parent
  region : valid at_.mem (scale parent pr.parent.layout.size)
  value : ValueAt pr.parent at_.mem parent index.toNat row

/-- An earlier concrete prefix captured a complete row. It published
    the indicated descriptor, whose backing bytes are still present. -/
def MaterializedAt (p : Frame.Order.Program) (policy : RunPolicy) (oracle : Provider.Oracle σ)
    (worker : Entry σ) (first src dst : Nat) (idx : Arg) (pr : ObjectShape.Projection)
    (now : Visit σ) :=
  ∃ (old : Visit σ) (parent : ByteView) (index : UInt64) (row : Reference.Value),
    old.here p policy oracle worker first ∧ Visit.Before p.graph policy oracle old now ∧ Materialized src idx pr old parent index row ∧
    readByteView now.slots dst = .ok (projection pr parent index.toNat) ∧
    Backing.Unchanged old.mem now.mem (scale parent pr.parent.layout.size)

theorem Link.previous (link : Link p worker.proc first last src dst idx pr)
    (types : Typed p.graph policy oracle root) (stack : Stack p.graph policy oracle root worker ks)
    (active : Joint p policy oracle worker now pc slots events m h) (lo : first < now) (hi : now ≤ last) :
    MaterializedAt p policy oracle worker first src dst idx pr ⟨pc,slots,events,m,h⟩ := by
  obtain ⟨y,n,site,outside⟩ := link.site
  obtain ⟨a,issued,rest⟩ := active.previous link.order site lo hi
  obtain ⟨arg,eq,homes⟩ := Frame.Homes.projection issued.match_
  have fetch := issued.step
  have ran := issued.ran
  rw [eq] at fetch ran
  have prior := issued.here.active
  have cur := (types.current stack prior).view
  have read := Frame.Homes.same_read homes (Frame.Homes.knowledge (prior.actual.size.symm.trans cur.backed.width) prior.actual.visit)
  obtain ⟨v,k,row,carrier,index,form,region,val,child,same⟩ := observed cur fetch link.width ran issued.effect (issued.accepted outside)
  refine ⟨a.prior,v,k,row,issued.here,rest.before issued,⟨carrier,read.trans index,form,region,val⟩,?_⟩
  let prop (s : Slots) (n : Memory) := readByteView s dst = .ok (projection pr v k.toNat) ∧
    Backing.Unchanged a.prior.mem n (scale v pr.parent.layout.size)
  have started : prop a.slots a.mem := by rw [same]; exact ⟨child,region,rfl⟩
  refine rest.carries link.preserved prop started ?_
  intro _ _ _ _ _ _ _ _ _ permitted step effect hold
  obtain ⟨child,memory⟩ := transmission permitted step effect hold.2.valid
  exact ⟨child.trans hold.1,memory.valid,memory.same.trans hold.2.same⟩

end Vive.Compiler.Correspondence.Framed.Indexed.Views
