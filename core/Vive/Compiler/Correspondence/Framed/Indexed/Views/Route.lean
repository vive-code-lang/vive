-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Framed.Indexed.Views.Projection
import Vive.Compiler.Correspondence.Framed.Indexed.Views.Selection
import Vive.Compiler.Correspondence.Framed.Indexed.Check

/-! Each coordinate is evaluated before lending the associated
    member. The next coordinate may require an arbitrary computation
    over the enclosing frame before the lent member is consumed. -/
namespace Vive.Compiler.Correspondence.Framed.Indexed.Views
open Core Reference
open Frame.Order (Increasing Reached)
open Frame.Order.Serial (Visit Entry Joint Stack)

def Part.at_ (x : Part Key) (index : UInt64) : Part Nat := x.map (fun _ => index.toNat)

theorem Part.position {x : Part Key} (pos : readArg s (x.next stop).arg = .ok k) : (x.at_ k).place = k.toNat := by
  cases x with
  | mk fs at_ =>
    cases at_ with
    | none =>
      change Except.ok (0 : UInt64) = _ at pos
      cases pos
      rfl
    | some _ => rfl

theorem Resolved.at_ {x : Part Key} (r : Resolved x rs ty child pr s ords) :
    Resolved (x.at_ k) rs ty child pr s ords := by
  refine ⟨r.fields,?_,r.resolution⟩
  simpa [Part.at_,Part.map] using r.indexed

/-- Trace the coordinates back through concrete visits in the same
    activation. A field ending the path uses the singleton index zero. -/
inductive Trace (p : Frame.Order.Program) (policy : RunPolicy) (oracle : Provider.Oracle σ)
    (worker : Entry σ) (stop : Nat) :
    Key → List (Part Key) → Visit σ → UInt64 → List (Part Nat) → Visit σ → Prop where
  | here (seen : v.here p policy oracle worker i.ready) (pos : readArg v.slots i.arg = .ok k) :
      Trace p policy oracle worker stop i [] v k [] v
  | then_ (seen : v.here p policy oracle worker i.ready) (pos : readArg v.slots i.arg = .ok k)
      (earlier : Visit.Before p.graph policy oracle v w)
      (tail_ : Trace p policy oracle worker stop (x.next stop) rest w j vals finish) :
      Trace p policy oracle worker stop i (x::rest) v k (x.at_ j::vals) finish

variable {σ : Type} {p : Frame.Order.Program} {q : CheckedProc} {policy : RunPolicy}
  {oracle : Provider.Oracle σ} {worker root : Entry σ} {v finish : Visit σ}

theorem Trace.start (path : Trace p policy oracle worker stop i xs v k parts finish) :
    v.here p policy oracle worker i.ready ∧ readArg v.slots i.arg = .ok k := by
  cases path <;> exact ⟨by assumption,by assumption⟩

/-- Evaluating the named path in its original decoded row and
    decoding the final selected view give exactly the same values. -/
theorem Route.read (path : Route p worker.proc stop leaf target end_ slot ty shape src i xs)
    (types : Typed p.graph policy oracle root) (stack : Stack p.graph policy oracle root worker ks)
    (at_ : finish.here p policy oracle worker stop)
    (carrier : readByteView finish.slots slot = .ok child) (pos : readArg finish.slots end_.arg = .ok index) :
    ∃ old parent k vals, Trace p policy oracle worker stop i xs old k vals finish ∧
      readByteView old.slots src = .ok parent ∧
      ∀ item, Selects p.graph.records ty shape old.mem parent k.toNat vals leaf item ↔
        ObjectCodec.ValueAt target finish.mem child index.toNat item := by
  induction path with
  | last ready => exact ⟨finish,child,index,[],.here (by rwa [ready]) pos,carrier,fun _ => Selects.whole⟩
  | @via from_ dst pr typ childTy s ords rest cur x link fields _ ih =>
    obtain ⟨middle,view,j,vals,trail,held,same⟩ := ih
    obtain ⟨old,parent,k,row,origin,before,value,sub,stable⟩ := link.previous types stack trail.start.1 link.before (Nat.le_refl _)
    cases Except.ok.inj (held.symm.trans sub)
    refine ⟨old,parent,k,x.at_ j::vals,.then_ origin value.pos before trail,value.carrier,?_⟩
    intro item
    rw [Selects.through fields.at_ ⟨value.layout,value.region,value.value⟩,Part.position trail.start.2]
    have backing : middle.mem.regions[(ObjectCodec.projection pr parent k.toNat).region]! =
        old.mem.regions[(ObjectCodec.projection pr parent k.toNat).region]! := stable.same
    exact (Selects.region backing).symm.trans (same item)

end Vive.Compiler.Correspondence.Framed.Indexed.Views
