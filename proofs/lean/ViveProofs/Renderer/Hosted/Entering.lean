-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.ScalarC.Hosted.Routes
import ViveProofs.Renderer.Hosted.Adapter
import ViveProofs.Renderer.Groups.Entering

/-! From a worker's actual arguments to a defined, ordered request
    at the external symbol named by the emitted adapter. -/
namespace ViveProofs.Renderer.Hosted
open Vive.Core Native Reference
open Vive.C.Scalar
open ScalarC.Hosted
open ScalarC.Workers (binding)
open Renderer.Groups (Stored)
variable {registry : Catalog} {p : Checked} {texts : List String} {b : Bridge registry p texts}
variable {ds : Option (List String)} {n : Typing.Notes} {s : Slots} {store : Store} {i j : Nat}

abbrev Before (b : Bridge registry p texts) (n : Typing.Notes) := Workers.Supplied (b.mask n b.pc)
abbrev passed (b : Bridge registry p texts) (store : Store) := b.site.transferred b.handler.params b.address store
def privateFrame (b : Bridge registry p texts) (store : Store) : Store :=
  fun j => if j < b.handler.params.length then passed b store j else none

structure Route (b : Bridge registry p texts) (n : Typing.Notes) (i j : Nat) where
  parent : Variable
  child : Variable
  port : Port
  src : binding b.caller.worker i = some parent
  dst : b.handler.params[j]? = some child
  mode : b.profile[j]? = some port
  ty : parent.ty = .u64
  targetTy : child.ty = .u64
  actual : b.site.args[j]? = some ⟨parent.place,child.pointer⟩
  ready : port.initial → Typing.Holds (b.mask n b.pc) i true
  staged : port.initial = false → child.pointer
  reference : b.site.referent b.address (b.address parent.place) = if child.pointer then some j else none

theorem route (valid : b.Enter n) (pos : b.args[j]? = some i) : Nonempty (Route b n i j) := by
  have spec := valid.2.2.2 (i,j) (List.mem_zipIdx_iff_getElem?.mpr pos)
  unfold ScalarC.Group.Route at spec
  split at spec
  · rename_i x y z px py pz
    obtain ⟨⟨ty,tTy,ready,staged⟩,actual,ref⟩ := spec
    exact ⟨⟨x,y,z,px,py,pz,ty,tTy,actual,ready,staged,ref⟩⟩
  · contradiction

theorem arity (valid : b.Enter n) : b.args.length = b.handler.params.length :=
  valid.2.1.trans b.callee.shape.2.1.symm

theorem routeAt (valid : b.Enter n) (bound : j < b.args.length) :
    ∃ i, b.args[j]? = some i ∧ Nonempty (Route b n i j) := by
  have pos := getElem?_pos b.args j bound
  exact ⟨_,pos,route valid pos⟩

theorem via_value (r : Route b n i j) (direct : r.child.pointer = false) : r.port.initial := by
  cases h : r.port.initial
  · have yes := r.staged h
    simp [direct] at yes
  · rfl

theorem transfer (live : Stored b.caller store s) (pre : Before b n s) (r : Route b n i j) :
    passed b store j = store (b.address r.parent.place) :=
  Groups.passed r.src r.dst r.actual (r.ty.trans r.targetTy.symm)
    (fun hp => pre i (r.ready (via_value r hp)) (live.bound r.src)) live

theorem enter (valid : b.Enter n) (live : Stored b.caller store s) (pre : Before b n s) :
    b.site.enter b.handler.params (fun _ => none) b.address store = some (privateFrame b store) := by
  have ar := valid.2.2.1.trans (arity valid)
  have all_ : ∀ j ∈ List.range b.handler.params.length, (passed b store j).isSome := by
    intro j mem
    obtain ⟨_,_,⟨r⟩⟩ := routeAt valid ((arity valid).symm ▸ List.mem_range.mp mem)
    obtain ⟨_,cell⟩ := live.allocated r.src
    rw [transfer live pre r,cell]; rfl
  unfold Invocation.enter
  rw [if_pos ⟨valid.1,ar,all_⟩]
  rfl

theorem cell_eq (live : Stored b.caller store s) (pre : Before b n s) (r : Route b n i j) :
    privateFrame b store j = store (b.address r.parent.place) := by
  rw [privateFrame,if_pos (List.getElem?_eq_some_iff.mp r.dst).1,transfer live pre r]

theorem matches_inputs (valid : b.Enter n) (live : Stored b.caller store s) (pre : Before b n s) :
    Incoming b.profile (gatherArgs s b.args) (privateFrame b store) := by
  intro j port decl
  obtain ⟨i,pos,⟨r⟩⟩ := routeAt valid (valid.2.1.symm ▸ (List.getElem?_eq_some_iff.mp decl).1)
  cases Option.some.inj (decl.symm.trans r.mode)
  rw [cell_eq live pre r]
  obtain ⟨old,cell,current⟩ := live.object i _ r.src
  rw [r.ty] at cell current
  refine ⟨old,cell,fun active => ?_⟩
  obtain ⟨u,held⟩ := pre _ (r.ready active) (live.bound r.src)
  obtain ⟨v,payload,fit,_,word⟩ := current u held
  refine ⟨intWord v,by rwa [Workers.decoded v fit],?_⟩
  rw [CallInventory.value_eq_join,Groups.actuals_slot pos (live.bound r.src),held,word (by decide)]
  rfl

def query (b : Bridge registry p texts) (s : Slots) (store : Store) (stack : List Program.Saved) :
    Vive.C.Scalar.Foreign.Query :=
  ⟨b.handler.symbol, arguments b.profile (gatherArgs s b.args),
    fun r => Vive.C.Scalar.Foreign.commit b.caller.worker b.site store stack (b.handler.finish (privateFrame b store) r) r.ok⟩

theorem ask (valid : b.Valid ds n) (live : Stored b.caller store s) (pre : Before b n s)
    (fetch : b.caller.worker.fetch (Vive.C.label b.pc) = some (.call b.site)) :
    Vive.C.Scalar.Foreign.effect texts b.caller.worker ⟨Vive.C.label b.pc,store⟩ stack =
      .query (query b s store stack) := by
  have miss : Worker.resolve texts b.site.symbol = none := Option.isNone_iff_eq_none.mp valid.1
  have taken := enter valid.2.2.1 live pre
  have data := captured b.callee.shape (matches_inputs valid.2.2.1 live pre)
  simp [Vive.C.Scalar.Foreign.effect,Program.step,fetch,Program.enter,miss,Vive.C.Scalar.Foreign.offer,
    b.callee.resolved,taken,Vive.C.Scalar.Foreign.Handler.request,data,query,guard]

end ViveProofs.Renderer.Hosted
