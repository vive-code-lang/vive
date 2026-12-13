-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Views.Loans.Anchors
import ViveProofs.Renderer.Views.Group.Projection

/-! Transfer one actual into a typed formal. A pointer can provide a
    vacant slot. A value argument has a live value. A window projects
    the original descriptor after the shared preflight. -/
namespace ViveProofs.Renderer.Views.Group
open Vive Vive.Core Reference Native ViewC.Group
open C.Views.Call (Site Route)
open FrameOccupancy.Composition (Inputs)
variable {p : Checked} {texts : List String} {f : Member p texts} {g : Endpoint p}
variable {site : Site} {xs : List Nat} {ws : List CallWindow} {yes no j : Nat}
variable {s : Reference.Slots} {m : Memory} {c : C.Views.Slots}
variable (b : Bridge f g site xs ws yes no)

private theorem present (input : Inputs rs g.proc.decl (Transfers.enter s b.plan)) (pos : b.plan[j]? = some a)
    (live : (g.proc.decl.args[j]?).any (·.live)) : (Transfers.read s a).isSome := by
  cases ty : g.proc.decl.args[j]? with
  | none => simp [ty] at live
  | some formal =>
    simp [ty] at live
    simpa [Transfers.enter,pos,live] using input.present _ _ ty

theorem found_view {k : Nat} (valid : C.Views.readView c k = some d) : c[k]? = some (some (.view d)) := by
  unfold C.Views.readView at valid
  split at valid <;> cases valid
  assumption

theorem pass (pins : Loans.Pinned f.worker label c) (input : Inputs rs g.proc.decl (Transfers.enter s b.plan)) (ready : Windows s xs ws)
    (accepted : Transfers.Guards s b.plan) (st : FrameStore f.worker m s c)
    (pos : b.plan[j]? = some a) (at_ : b.routes[j]? = some r) :
    ∃ u, r.pass f.worker.vars c m.regions = some u ∧ Corresponds m (Transfers.read s a) u ∧
      (editable g.params j → Covered (footprint f.worker.vars c) u) := by
  obtain ⟨slot,wr,inside,need,permit,_,scope⟩ := bound b pos at_
  cases src : a.window <;> cases dst : r.window
  case none.some | some.none => simp [src,dst,window] at scope
  case none.none =>
    have plain : Transfers.read s a = s[a.slot]! := by simp [Transfers.read,src]
    have declared := C.Views.Call.addressable b.placed (List.mem_of_getElem? at_)
    have eq := cell st inside (.inr (slot ▸ declared))
    have h : a.slot < c.size := st.physical_bound inside
    have get : c[a.slot]? = some c[a.slot]! := by rw [getElem?_pos c _ h,getElem!_pos c _ h]
    refine ⟨c[a.slot]!,?_,by rwa [plain],fun v => covered (permit v) get⟩
    simp only [Route.pass,pins.actual,dst,slot,wr,get,Option.join]
    cases write : a.writes
    · have ok := present b input pos (need write)
      rw [plain] at ok
      obtain ⟨v,hv⟩ := Option.isSome_iff_exists.mp ok
      obtain ⟨u,hit,_⟩ := eq v hv
      rw [hit]; rfl
    · rfl
  case some.some pair lit =>
    obtain ⟨w,test⟩ := pair
    rw [src,dst] at scope
    obtain ⟨⟨unit,width⟩,scope⟩ := scope
    obtain ⟨v,i,n,get,first,len,nFit,iFit⟩ := fits b ready accepted pos src
    obtain ⟨d,load,enc,live⟩ := st.view get
    obtain ⟨child,ptr,held,sub⟩ := projected_view (i := i) (n := n) enc live (by omega)
    have from_ := integer (st.arg first scope.2.1)
    have size_ := integer (st.arg len scope.2.2)
    refine ⟨some (.view child),by simp [Route.pass,dst,slot,load,from_,size_,width,ptr],?_,?_⟩
    · intro u hv
      have value_ : Transfers.read s a = some (.byteView (projected v i n)) := by
        simp [Transfers.read,src,get,first,len,unit,projected,Except.toOption]
      cases Option.some.inj (value_.symm.trans hv)
      exact ⟨_,rfl,held⟩
    · intro mode v eq
      cases eq
      exact sub.trans (covered (permit mode) (found_view load) _ rfl)

end ViveProofs.Renderer.Views.Group
