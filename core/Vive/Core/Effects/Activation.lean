-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Effects.Knowledge

namespace Vive.Core.Effects.Control

variable {contracts : Contracts}

private theorem Matches.join (h : Matches env s v) (outgoing : Matches env out returned)
    (writes : List (Nat × Nat)) :
    Matches env (writes.foldl (fun s (i,j) => s.set! i out[j]!) s)
      (writes.foldl (fun s (i,j) => s.set! i returned[j]!) v) := by
  induction writes generalizing s v with
  | nil => exact h
  | cons a rest ih => cases a; exact ih (h.set _ (outgoing.slot _))

theorem Matches.restore (h : Matches env s v) (r : Matches env out returned) (args : List Nat) :
    Matches env (CallSlots.restore s args out) (Reference.restoreArgs v args returned) := by
  rw [← CallSlots.restore_eq]
  exact h.join r args.zipIdx

theorem Matches.views (h : Matches env s v) (parents : List (Nat × Reference.ByteView)) :
    Matches env (erase s (parents.map Prod.fst)) (Reference.restoreParents parents v) := by
  induction parents generalizing s v with
  | nil => exact h
  | cons item _ ih => cases item; exact ih (h.set _ (Known.opaque _ _))

theorem Matches.gather (h : Matches env s v) (args : List Nat) :
    Matches env (CallSlots.gather s args) ((args.map fun i => v[i]!).toArray) := by
  rw [← CallSlots.gather_eq]
  refine ⟨by simp,?_⟩
  intro i
  by_cases inside : i < args.length
  · rw [getElem!_pos _ _ (by simpa using inside),
        getElem!_pos _ _ (by simpa using inside)]
    simpa using h.slot args[i]
  · rw [getElem!_neg _ _ (by simpa using inside)]
    exact Known.opaque _ _

theorem Matches.prepare (h : Matches env s v)
    (ok : Reference.prepareCall v args ws = .ok (some (values,parents))) :
    Matches env (erase (CallSlots.gather s args) (ws.map (·.position))) values ∧
      parents.map Prod.fst = (ws.map (·.position)).reverse := by
  obtain ⟨children,rfl,keys,kept⟩ := Reference.prepare_views ok
  exact ⟨keys ▸ (h.gather args).views children,kept⟩

theorem Matches.enter (h : Matches env s v) (q : CheckedProc) :
    Matches env (enter q s).slots (Reference.entrySlots q v) := by
  have shape : (Control.enter q s).slots.size = (Reference.entrySlots q v).size := by
    simp [Control.enter,Reference.entrySlots,h.sizeEq]
  refine ⟨shape,?_⟩
  intro i
  by_cases inside : i < (Control.enter q s).slots.size
  · rw [getElem!_pos (Control.enter q s).slots i inside,getElem!_pos (Reference.entrySlots q v) i (shape ▸ inside)]
    by_cases formal : i < s.size
    · have other := h.sizeEq ▸ formal
      simpa [Control.enter,Reference.entrySlots,formal,other,getElem!_pos s i formal,getElem!_pos v i other] using h.slot i
    · simp only [Control.enter,Array.getElem_append,formal,↓reduceDIte,Array.getElem_replicate]
      exact Known.opaque _ _
  · rw [getElem!_neg (Control.enter q s).slots i inside]
    exact Known.opaque _ _

theorem Matches.initial (size : env.inputs.size = q.decl.args.length) :
    Matches env (initial q track) env.inputs := by
  refine ⟨by simp [Control.initial, size],?_⟩
  intro i
  by_cases inside : i < (Control.initial q track).size
  · rw [getElem!_pos (Control.initial q track) i inside]
    simp only [Control.initial, Array.getElem_mapIdx]
    split
    · exact Known.input _ _
    · exact Known.opaque _ _
  · rw [getElem!_neg (Control.initial q track) i inside]
    exact Known.opaque _ _

/-- The returning frame and the suspended callers remember the same
    destinations, window positions and continuations as Reference. -/
structure Frame.Agrees (env : Handles) (site : Frame) (live : Reference.Machine.Frame) : Prop where
  name : site.name = live.proc.decl.name
  pc : site.pc = live.pc
  slots : Matches env site.slots live.slots

inductive Saved (env : Handles) : List Caller → List Reference.Machine.Continuation → Prop
  | empty : Saved env [] []
  | push (parent : Frame.Agrees env site live) (rest : Saved env trail stack) :
      Saved env (⟨site,args,parents.map Prod.fst,y,n⟩ :: trail) (⟨live,args,parents,y,n⟩ :: stack)

structure Tracks (env : Handles) (t : Thread) (f : Reference.Machine.Frame)
    (stk : List Reference.Machine.Continuation) : Prop where
  current : Frame.Agrees env t.active f
  stack : Saved env t.saved stk

theorem Tracks.enter (a : Matches env xs values) (q : CheckedProc) :
    Frame.Agrees env (enter q xs) (Reference.Machine.frame q values) :=
  ⟨rfl,rfl,a.enter q⟩

theorem Tracks.initial (size : env.inputs.size = q.decl.args.length) :
    Tracks env (network p q contracts).start (Reference.Machine.frame q env.inputs) [] :=
  ⟨Tracks.enter (Matches.initial size) q, .empty⟩

theorem Tracks.call (h : Tracks env t f stk)
    (ready : Reference.prepareCall f.slots args ws = .ok (some (input,parents))) :
    Tracks env (t.call q args (CallSlots.gather t.active.slots args) y n ws)
      (Reference.Machine.frame q input)
      (⟨{f with slots := Reference.moveArgs f.slots args},args,parents,y,n⟩::stk) := by
  obtain ⟨same,kept⟩ := h.current.slots.prepare ready
  refine ⟨Tracks.enter same q,?_⟩
  simp only [Thread.call, ← kept]
  exact .push ⟨h.current.name,h.current.pc,h.current.slots.clear args⟩ h.stack

theorem Tracks.rejoin (h : Tracks env t f stk)
    (left : Matches env x.active.slots xs) (right : Matches env y.active.slots ys) :
    Tracks env (joined t gate a x b y)
      {f with pc := gate.continuation a b, slots := (Reference.restoreArgs
        (Reference.restoreArgs (Reference.moveArgs f.slots (gate.left.slots ++ gate.right.slots)) gate.left.slots xs)
        gate.right.slots ys)} stk :=
  ⟨⟨h.current.name,rfl,((h.current.slots.clear _).restore left _).restore right _⟩,h.stack⟩

end Vive.Core.Effects.Control
