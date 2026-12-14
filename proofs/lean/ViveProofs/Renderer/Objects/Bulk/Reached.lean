-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Rendered.ObjectCopies
import ViveProofs.Renderer.Objects.Compiled
import ViveProofs.Renderer.Objects.Bulk.Geometry
import ViveProofs.Renderer.Objects.Bulk.Slice
import ViveProofs.Renderer.Objects.Bulk.Uniform
import ViveProofs.Renderer.Objects.Bulk.Fixed

namespace ViveProofs.Renderer.Objects.Bulk
open Vive Core Reference Native
open ObjectC.Machine (arguments)
open Compiler.Rendered.ObjectCopies
open C.Objects.Machine (Bases)
open C.Objects.Bulk (Cycle Job)

private theorem walkSingle {w : C.Objects.Machine.Code} (a : ∀ l, C.Objects.Bulk.Plain (C.Objects.Group.lookup w l)) (fuel : Nat) :
    C.Objects.Group.walk resolve base fuel (.go w f []) =
      C.Objects.Group.update w [] (C.Objects.Bulk.cold w base fuel f) := by
  induction fuel generalizing f with
  | zero => rfl
  | succ n ih =>
    have step : C.Objects.Group.step resolve base w f [] =
        C.Objects.Group.update w [] (C.Objects.Bulk.coldStep w base f) := by
      have plain := a f.label
      simp only [C.Objects.Bulk.coldStep,C.Objects.Group.step]
      generalize C.Objects.Group.lookup w f.label = stmt at plain ⊢
      cases stmt with
      | none => rfl
      | some b =>
        cases b with
        | call | fault => contradiction
        | atom op =>
          simp only [C.Objects.Group.perform,id_eq]
          cases (op.eval w.worker.vars f.slots f.heap base).getD .undefined <;> rfl
        | local_ op =>
          simp only [C.Objects.Group.perform,id_eq,List.map_nil]
          cases op.eval w.worker.vars f.slots [] base f.heap <;> rfl
    rw [C.Objects.Group.walk,C.Objects.Group.advance,step,C.Objects.Bulk.cold,C.Objects.Bulk.iterate]
    cases C.Objects.Bulk.coldStep w base f with
    | running _ => exact ih
    | returned _ _ _ | fault _ _ | undefined => cases n <;> rfl

variable {p : Checked} {l : Native.Lowering} {u : C.TranslationUnit}
variable (c : Compiler.Rendered.ObjectWorkers.Certificate p l root u)

private theorem state (a : ∀ l, C.Objects.Bulk.Plain (C.Objects.Group.lookup c.link.image.worker l)) (n : Nat) :
    C.Objects.Group.state u (l.toModule.symbol root) base n s heap =
      C.Objects.Group.update c.link.image.worker []
        (C.Objects.Bulk.cold c.link.image.worker base n (C.Objects.Machine.initial c.link.image.worker s heap)) := by
  rw [C.Objects.Group.state_eq,C.Objects.Group.start,C.Objects.Group.begin_,c.link.image.parsed]
  exact walkSingle a n

theorem cold (a : ∀ l, C.Objects.Bulk.Plain (C.Objects.Group.lookup c.link.image.worker l)) (n : Nat) :
    Objects.execute l root u base args m n =
      C.Objects.Bulk.cold c.link.image.worker base n (C.Objects.Machine.initial c.link.image.worker (arguments args) m.regions) := by
  rw [Objects.execute,C.Objects.Group.run,state c a]
  cases C.Objects.Bulk.cold .. <;> rfl

private theorem resident
    (cur : Group.Current c.link.image c.link.target.notes policy base m c.link.image.top start pc s cells [])
    (at_ : Held c pc i k) :
    ∃ x d, cells[i]? = some (some d) ∧ ObjectC.Machine.Holds c.link.image.scope.alignments base m k x d := by
  obtain ⟨x,h,_⟩ := (cur.typed.physical.slot i).get at_.2.2
  have bound : i < s.size := by rw [cur.store.width]; exact Nat.lt_of_lt_of_le at_.2.1 cur.store.fits
  obtain ⟨d,hd,hx⟩ := cur.store.has at_.2.1 (show s[i]? = some (some x) by simpa [getElem!_pos, bound] using h)
  exact ⟨x,d,hd,at_.1 ▸ hx⟩

private theorem boundResident
    (cur : Group.Current c.link.image c.link.target.notes policy base m c.link.image.top start pc s cells [])
    (at_ : HeldBound c pc bound) : ∃ v, LimitAt cells v bound := by
  cases bound with
  | lit v => exact ⟨v,rfl⟩
  | reg i =>
    obtain ⟨_,_,slot,held⟩ := resident c cur at_
    cases held
    exact ⟨_,slot⟩

/-- A fill reads initialized bytes from a live value. A copy reads
    a descriptor with a complete physical extent. -/
def LiveInput (loop : C.Objects.Bulk.Loop c.link.image.worker g)
    (base : Bases) (m : Memory) (cells : C.Objects.Machine.Slots) (j : Job) : Prop :=
  match loop with
  | .fixed _ => j.src = j.dst
  | .fill p =>
    j.src = j.dst ∧ ∃ val buf, cells[p.src]? = some (some (.inline buf)) ∧
      buf.size = g.width ∧ ObjectC.ImageAt p.shape val buf
  | _ =>
    cells[loop.counter.src]? = some (some (.descriptor j.src)) ∧
      ObjectC.Machine.Live c.link.image.scope.alignments base m j.src j.width (loop matches .slice ..)

/-- Nonempty ranges additionally require non-null host pointers for
    the runtime helper correspondence. -/
def LiveJob (p : C.Objects.Bulk.Loop c.link.image.worker g) (base : Bases) (w : C.Objects.Machine.Frame) :=
  ∃ (j : Job) (m : Memory), j.width = g.width ∧ Progress p.counter j w.slots j.first ∧ m.regions = w.heap ∧
    LiveInput c p base m w.slots j ∧
    ObjectC.Machine.Live c.link.image.scope.alignments base m j.dst j.width ∧
    ∀ i ∈ p.temps, i < w.slots.size

private theorem ready {b : C.Objects.Bulk.Loop c.link.image.worker g} (layout : Layout c b)
    (cur : Group.Current c.link.image c.link.target.notes policy base m c.link.image.top start pc s cells [])
    (head : C.label pc = g.header) : LiveJob c b base ⟨C.label pc,cells,m.regions⟩ := by
  obtain ⟨_,_,_,hit,_⟩ := Typed.site c.link.target.checked.typed cur.typed.position.reached
  obtain ⟨idx,stop,src,dst⟩ := layout.2 ⟨pc,(Array.getElem?_eq_some_iff.mp hit).1⟩ head
  obtain ⟨_,_,i,ki⟩ := resident c cur idx
  obtain ⟨_,n⟩ := boundResident c cur stop
  obtain ⟨val,data,s,ks⟩ := resident c cur src
  obtain ⟨_,_,d,kd⟩ := resident c cur dst
  have room : ∀ i ∈ b.temps, i < cells.size := by rw [cur.store.size]; exact layout.1
  have tmp : b.counter.temp < cells.size := by
    by_cases same : b.counter.temp = b.counter.src
    · rw [same]; exact (Array.getElem?_eq_some_iff.mp s).1
    apply room
    cases b <;> simp [C.Objects.Bulk.Loop.counter] at same <;>
      simp [C.Objects.Bulk.Loop.temps,C.Objects.Bulk.Loop.counter,C.Objects.Bulk.Fill.temps,same]
  cases ki
  cases kd with | @view dstView _ target =>
    cases b with
    | fixed p =>
      exact ⟨⟨dstView,_,_,_,g.width⟩,m,rfl,⟨i,n,d,tmp⟩,rfl,rfl,target,room⟩
    | fill p =>
      cases ks with | packed width image =>
        refine ⟨⟨dstView,_,_,_,g.width⟩,m,rfl,⟨i,n,d,tmp⟩,rfl,?_,target,room⟩
        exact ⟨rfl,val,_,s,width.trans p.width,by omega,image.raw⟩
    | copy p =>
      cases ks with | @view src _ source =>
        refine ⟨⟨src,_,_,_,g.width⟩,m,rfl,⟨i,n,d,tmp⟩,rfl,?_,target,room⟩
        exact ⟨s,source⟩
    | slice p =>
      cases ks with | @external src _ _ _ source _ _ _ _ =>
        refine ⟨⟨src,_,_,_,g.width⟩,m,rfl,⟨i,n,d,tmp⟩,rfl,?_,target,room⟩
        exact ⟨s,p.width ▸ source⟩

theorem header (a : ∀ l, C.Objects.Bulk.Plain (C.Objects.Group.lookup c.link.image.worker l)) {b : C.Objects.Bulk.Loop c.link.image.worker g} (layout : Layout c b)
    (init : Initial c base args m)
    (ran : C.Objects.Bulk.cold c.link.image.worker base n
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

private theorem shortcut {b : C.Objects.Bulk.Loop c.link.image.worker g} (h : LiveJob c b base w) :
    Shortcut c.link.image.worker g base b.temps w.slots w.heap := by
  obtain ⟨j,m,width,progress,heap,src,dst,room⟩ := h
  cases b with
  | fixed p => exact fixedShortcut p src width progress (fun yes => heap ▸ fixedFits yes dst.resident)
  | copy p =>
    obtain ⟨slot,live⟩ := src
    exact copyShortcut (p := p) ⟨j,width,progress,slot,
      fun yes => heap ▸ fits yes live.resident dst.resident⟩
  | slice p =>
    obtain ⟨slot,live⟩ := src
    exact SliceReady.shortcut (p := p) ⟨j,width,progress,slot,room p.ref (by simp [C.Objects.Bulk.Loop.temps]),
      fun yes => heap ▸ fits yes live.resident dst.resident⟩
  | fill p =>
    obtain ⟨same,v,buf,slot,len,image⟩ := src
    exact FillReady.shortcut (p := p) ⟨j,same,width,progress,v,buf,slot,len,image,
      fun _ _ yes => heap ▸ fill_fits yes dst.resident⟩

theorem safe (pair : C.Objects.Bulk.Transfer hot c.link.image.worker) (layout : Layout c pair.cycle)
    (init : Initial c base args m) :
    Safe pair.toPair base pair.cycle.temps (C.Objects.Machine.initial c.link.image.worker (arguments args) m.regions) := by
  refine ⟨?_,?_,?_⟩
  · cases pair.cycle with
    | fill p =>
      rcases p.read with ⟨same,_⟩ | ⟨staged,_⟩
      · simp [C.Objects.Bulk.Loop.temps,C.Objects.Bulk.Fill.temps,same]
      · simpa [C.Objects.Bulk.Loop.temps,C.Objects.Bulk.Fill.temps,staged.1] using staged.2
    | copy p | fixed p => simpa [C.Objects.Bulk.Loop.temps,C.Objects.Bulk.Loop.counter] using p.staged.2
    | slice p => simpa [C.Objects.Bulk.Loop.temps] using And.intro p.staged.2 p.privateRef
  · intro n
    rw [←cold c pair.plain n]
    exact Objects.defined c init n
  · intro n w ran at_
    exact shortcut c (header c pair.plain layout init ran at_)

end ViveProofs.Renderer.Objects.Bulk
