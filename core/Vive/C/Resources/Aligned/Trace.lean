-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Resources.Aligned.Release
import Vive.C.Resources.Aligned.Registry
import Vive.C.Resources.Execute

/-! A disposal trace retains the physical snapshot in declaration and
visit order. At each host-owned storage endpoint, record the layout
tuple and the base returned to the allocator. A null data pointer
still clears its descriptor and contributes no free hook. -/
namespace Vive.C.Resources.Aligned

open Mapped.Owners (Buffer Event Ledger Helpers)

inductive Step where
  | owner (b : Buffer)
  | storage (allocation : Allocation) (snapshot : List Payload) (call_ : Option Receipt)
  deriving Repr,DecidableEq

def Step.item : Step → Resources.Release
  | .owner b => .owner b
  | .storage a xs _ => .storage a xs

def Step.event : Step → Option Event
  | .owner b => some (.free b.pointer)
  | .storage _ _ r => r.map fun t => .free (some t.base.toNat)

def Step.ok (text : String) (k : Container) (g : Geometry) : Step → Prop
  | .owner _ => True
  | .storage a _ v => Accurate text k g a v

def receive (text : String) (k : Container) (g : Geometry) (m : Pointers) : Resources.Release → Option Step
  | .owner b => some (.owner b)
  | .storage a values => (release text k g m a).map (.storage a values)

def Backs (k : Container) (g : Geometry) (m : Pointers) (log : Trace) :=
  ∀ a values, Release.storage a values ∈ log → Backed k g m a

def collect (text : String) (k : Container) (g : Geometry) (m : Pointers) (log : Trace) :=
  log.mapM (receive text k g m)

theorem collected (rt : Runtime text) (backs : Backs k g pointers log) :
    ∃ xs, collect text k g pointers log = some xs ∧ xs.map Step.item = log ∧ ∀ x ∈ xs, x.ok text k g := by
  unfold collect
  induction log with
  | nil => exact ⟨[],rfl,rfl,by simp⟩
  | cons h rest ih =>
    obtain ⟨ys,run_,same,ok⟩ := ih (fun a values mem => backs a values (.tail _ mem))
    obtain ⟨step_,got,original,valid⟩ : ∃ y, receive text k g pointers h = some y ∧ y.item = h ∧ y.ok text k g := by
      cases h with
      | owner b => exact ⟨.owner b,rfl,rfl,trivial⟩
      | storage a vs =>
        obtain ⟨actual,read,accurate⟩ := released rt (backs a vs (.head _))
        exact ⟨.storage a vs actual,by simp [receive,read],rfl,accurate⟩
    refine ⟨step_::ys,by simp [List.mapM_cons,got,run_],by simp [original,same],?_⟩
    intro y hy
    rcases List.mem_cons.mp hy with rfl | h
    · exact valid
    · exact ok y h

def recorded (before current : Ledger) (xs : List Step) :=
  {current with events := before.events ++ (xs.filterMap Step.event).toArray}

def enact (rt : Helpers) (book : Ledger) (xs : List Step) :=
  (Trace.replay rt book (xs.map Step.item)).map fun resulting => recorded book resulting xs

abbrev Layout := String → Geometry

def steps (profile : Profile) (layout : Layout) (m : Pointers) (defs : List String)
    (header ty method : String) (x : Payload) := do
  let plan ← (select (Resources.read defs) profile).plan ty method
  let (cleared,log) ← plan.runBy (clear header profile.container) x
  let steps ← collect header profile.container (layout profile.element) m log
  return (cleared,steps)

end Vive.C.Resources.Aligned
