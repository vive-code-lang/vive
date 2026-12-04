-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Rendered.ObjectCopies
import ViveProofs.Renderer.Objects.Compiled
import ViveProofs.Renderer.Objects.Bulk.Geometry
import ViveProofs.Renderer.Objects.Bulk.Ready

namespace ViveProofs.Renderer.Objects.Bulk
open Vive Core Reference Native
open ObjectC.Machine (arguments)
open Compiler.Rendered.ObjectCopies
open C.Objects.Machine (Bases)
open C.Objects.Bulk (Cycle Job)

private theorem walk (a : Atomic w) (fuel : Nat) :
    C.Objects.Group.walk resolve base fuel (.go w f []) =
      C.Objects.Group.update w [] (C.Objects.Machine.execute w base fuel f) := by
  induction fuel generalizing f with
  | zero => rfl
  | succ n ih =>
    have step : C.Objects.Group.step resolve base w f [] =
        C.Objects.Group.update w [] (C.Objects.Machine.step w base f) := by
      rw [C.Objects.Group.step,a,C.Objects.Machine.step]
      cases w.fetch f.label <;> rfl
    rw [C.Objects.Group.walk,C.Objects.Group.advance,step,C.Objects.Machine.execute]
    cases C.Objects.Machine.step w base f with
    | running _ => exact ih
    | returned _ _ _ | fault _ _ | undefined => cases n <;> rfl

variable {p : Checked} {l : Native.Lowering} {u : C.TranslationUnit}
variable (c : Compiler.Rendered.ObjectWorkers.Certificate p l root u)

private theorem state (a : Atomic c.link.image.worker) (n : Nat) :
    C.Objects.Group.state u (l.toModule.symbol root) base n s heap =
      C.Objects.Group.update c.link.image.worker []
        (C.Objects.Machine.execute c.link.image.worker base n (C.Objects.Machine.initial c.link.image.worker s heap)) := by
  rw [C.Objects.Group.state_eq,C.Objects.Group.start,C.Objects.Group.begin_,c.link.image.parsed]
  exact walk a n

theorem cold (a : Atomic c.link.image.worker) (n : Nat) :
    Objects.execute l root u base args m n =
      C.Objects.Machine.execute c.link.image.worker base n (C.Objects.Machine.initial c.link.image.worker (arguments args) m.regions) := by
  rw [Objects.execute,C.Objects.Group.run,state c a]
  cases C.Objects.Machine.execute .. <;> rfl

private theorem resident
    (cur : Group.Current c.link.image c.link.target.notes policy base m c.link.image.top start pc s cells [])
    (at_ : Held c pc i k) :
    ∃ x d, cells[i]? = some (some d) ∧ ObjectC.Machine.Holds c.link.image.scope.alignments base m k x d := by
  obtain ⟨x,h,_⟩ := (cur.typed.physical.slot i).get at_.2.2
  have bound : i < s.size := by rw [cur.store.width]; exact Nat.lt_of_lt_of_le at_.2.1 cur.store.fits
  obtain ⟨d,hd,hx⟩ := cur.store.has at_.2.1 (show s[i]? = some (some x) by simpa [getElem!_pos, bound] using h)
  exact ⟨x,d,hd,at_.1 ▸ hx⟩

/-- At the scalar header both ranges have complete physical extents.
    A nonempty range additionally needs a non-null host pointer for
    the runtime helper correspondence. -/
def LiveJob (b : Cycle c.link.image.worker g) (base : Bases) (w : C.Objects.Machine.Frame) :=
  ∃ (j : Job) (m : Memory), j.width = g.width ∧ Position b j w.slots j.first ∧ m.regions = w.heap ∧
    ObjectC.Machine.Live c.link.image.scope.alignments base m j.src j.width ∧
    ObjectC.Machine.Live c.link.image.scope.alignments base m j.dst j.width

private theorem ready {b : Cycle c.link.image.worker g} (layout : Layout c b)
    (cur : Group.Current c.link.image c.link.target.notes policy base m c.link.image.top start pc s cells [])
    (head : C.label pc = g.header) : LiveJob c b base ⟨C.label pc,cells,m.regions⟩ := by
  obtain ⟨_,_,_,hit,_⟩ := Typed.site c.link.target.checked.typed cur.typed.position.reached
  obtain ⟨idx,stop,src,dst⟩ := layout.2 ⟨pc,(Array.getElem?_eq_some_iff.mp hit).1⟩ head
  obtain ⟨_,_,i,ki⟩ := resident c cur idx
  obtain ⟨_,_,n,kn⟩ := resident c cur stop
  obtain ⟨_,_,s,ks⟩ := resident c cur src
  obtain ⟨_,_,d,kd⟩ := resident c cur dst
  cases ki; cases kn
  cases ks with | view source =>
    cases kd with | view target =>
      exact ⟨⟨_,_,_,_,g.width⟩,m,rfl,⟨i,n,s,d,cur.store.size.symm ▸ layout.1⟩,rfl,source,target⟩

theorem header (a : Atomic c.link.image.worker) {b : Cycle c.link.image.worker g} (layout : Layout c b)
    (init : Initial c base args m)
    (ran : C.Objects.Machine.execute c.link.image.worker base n
      (C.Objects.Machine.initial c.link.image.worker (arguments args) m.regions) = .running w)
    (at_ : w.label = g.header) : LiveJob c b base w := by
  obtain ⟨_,pair,_⟩ := Objects.activations c init {} n
  rw [state c a n,ran] at pair
  generalize h : C.Objects.Group.update c.link.image.worker [] (.running w) = reached at pair
  cases pair with
  | done | fault => contradiction
  | active cur stack =>
    cases stack with
    | push => simp [C.Objects.Group.update] at h
    | root =>
      cases h
      exact ready c layout cur at_

theorem safe (a : Atomic c.link.image.worker) {b : Cycle c.link.image.worker g} (layout : Layout c b)
    (init : Initial c base args m) : Safe b base (C.Objects.Machine.initial c.link.image.worker (arguments args) m.regions) := by
  constructor
  · intro n
    rw [←cold c a n]
    exact Objects.defined c init n
  · intro n w ran at_
    obtain ⟨j,_,width,pos,heap,src,dst⟩ := header c a layout init ran at_
    exact ⟨j,width,pos,fun yes => heap ▸ fits yes src.resident dst.resident⟩

end ViveProofs.Renderer.Objects.Bulk
