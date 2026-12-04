-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Service.Runtime.Mutex.Phase

/-!
# Refinement of individual mutex transitions

The lock permits one owner. A waiting test releases the lock before
retrying. A contending thread leaves the holder's cursor in place.
The CPU steps that precede release are invisible to other users of
this monitor.
-/
namespace Vive.C.Service.Runtime.Mutex

inductive Step (files : Files) (mode : Bool) (m : Monitor) : Nat → Phase m → Option Event → Phase m → Prop
  | acquire {c : Call} (parsed : c.parsed files mode m) (start : read m c.input = w) :
      Step files mode m c.lane (.vacant w) none (.held c ⟨c.input,none⟩)
  | work {a : Cursor} {c : Call} {b : Cursor} (more : a.next c.code = .more b) :
      Step files mode m c.lane (.held c a) none (.held c b)
  | release {a : Cursor} {c : Call} {ans : Result Outcome} (done : a.next c.code = .finish ans) :
      Step files mode m c.lane (.held c a) (some ⟨c,ans⟩) (Mutex.release m ⟨c,ans⟩)
  | contend {c : Call} (peer : lane ≠ c.lane) :
      Step files mode m lane (.held c a) none (.held c a)

def Action (files : Files) (mode : Bool) (m : Monitor) (old : Memory m) (e : Option Event) (next : Memory m) :=
  match e with
  | none => old = next
  | some value => value.valid files mode m ∧ value.before m = old ∧ value.after m = next

theorem Step.exclusive (step : Step files mode m who s e t) (peer : s.owner = some holder)
    (other : who ≠ holder) : t = s ∧ e = none := by
  cases step <;> simp_all [Phase.owner]

theorem Step.refines (step : Step files mode m who s e t) (good : s.coherent files mode) :
    t.coherent files mode ∧ Action files mode m s.snapshot e t.snapshot := by
  cases step with
  | acquire parsed original => exact ⟨⟨parsed,rfl⟩,original.symm⟩
  | contend _ => exact ⟨good,rfl⟩
  | @work a c b more =>
    have val := Cursor.advance c.code a
    rw [more] at val
    exact ⟨⟨good.1,val.trans good.2⟩,rfl⟩
  | @release a c ans done =>
    have val := Cursor.advance c.code a
    rw [done] at val
    have eq : c.code.run c.input = ans := (val.trans good.2).symm
    have ran : invoke files mode c.method c.input = some ans := by
      rw [invoke,good.1.1]
      exact congrArg some eq
    exact ⟨coherent_release,⟨good.1,ran⟩,rfl,released.symm⟩

end Vive.C.Service.Runtime.Mutex
