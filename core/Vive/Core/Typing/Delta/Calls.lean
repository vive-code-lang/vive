-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Typing.Delta

/-! Fold a callable's advertised formal states into the caller's frame.
    A retained borrowed parameter keeps the state of its actual. -/
namespace Vive.Core.Typing

def callWrites (g : Env) (d : Proc) (args : List Nat) (ok : Bool) :=
  (args.zip d.args).filterMap fun (i,s) => (capture g d args i s ok).map (i,·)

def callFrame (g : Env) (s : Frame) (d : Proc) (args : List Nat) (ok : Bool) :=
  applyChanges s (callWrites g d args ok)

theorem result_call (found : g.callee n = some d) :
    result g f (.call n ts args windows) ok = callFrame g f d args ok := by
  change callFrame g f ((g.callee n).getD default) args ok = _
  rw [found]; rfl

def captureStep (g : Env) (d : Proc) (args : List Nat) (ok : Bool) (s : Frame) (pair : Nat × Slot) :=
  (capture g d args pair.1 pair.2 ok).elim s (s.setIfInBounds pair.1 ·)

theorem callFrame_eq (g : Env) (d : Proc) (args : List Nat) (ok : Bool) :
    callFrame g s d args ok = (args.zip d.args).foldl (captureStep g d args ok) s := by
  let write := fun (p : Nat × Slot) => capture g d args p.1 p.2 ok
  have fold (ps : List (Nat × Slot)) (s : Frame) :
      applyChanges s (ps.filterMap fun x => (write x).map (x.1,·)) = ps.foldl (captureStep g d args ok) s := by
    induction ps generalizing s with
    | nil => rfl
    | cons p ps ih =>
      rw [List.foldl_cons,←ih,List.filterMap_cons]
      unfold captureStep
      change _ = applyChanges ((write p).elim _ _) _
      cases write p <;> rfl
  exact fold _ s

def capturesBoth (g : Env) (d : Proc) (args : List Nat) (row : MProd Frame Frame) (pair : Nat × Slot) :=
  MProd.mk (captureStep g d args false row.1 pair) (captureStep g d args true row.2 pair)

theorem capturesBoth_eq (g : Env) (d : Proc) (args : List Nat) :
    (args.zip d.args).foldl (capturesBoth g d args) ⟨s,s⟩ = ⟨callFrame g s d args false,callFrame g s d args true⟩ := by
  have fold (ps : List (Nat × Slot)) (a b : Frame) :
      ps.foldl (capturesBoth g d args) ⟨a,b⟩ =
      ⟨ps.foldl (captureStep g d args false) a, ps.foldl (captureStep g d args true) b⟩ := by
    induction ps generalizing a b with
    | nil => rfl
    | cons p ps ih => exact ih _ _
  rw [callFrame_eq,callFrame_eq,fold]

/-- Borrowed inputs with no declared parent remain present on both exits. -/
def Retained (d : Proc) := ∀ slot ∈ d.args, slot.ty.isBorrowed → slot.origins = none →
  d.liveOnExit true slot ∧ d.liveOnExit false slot

theorem Retained.exit (h : Retained d) (mem : s ∈ d.args) (borrowed : s.ty.isBorrowed)
    (none_ : s.origins = none) (ok : Bool) : d.liveOnExit ok s := by
  cases ok
  · exact (h _ mem borrowed none_).2
  exact (h _ mem borrowed none_).1

theorem Retained.capture (h : Retained d) (mem : s ∈ d.args) (nil : s.origins = none) :
    Typing.capture g d args i s ok =
      (if s.ty.isBorrowed then none else some (if d.liveOnExit ok s then .live else .vacant)) := by
  cases borrow : s.ty.isBorrowed
  · cases ex : d.liveOnExit ok s <;> simp [Typing.capture,ex,borrow,formalRoots,origins,nil]
  simp [Typing.capture,h.exit mem borrow nil ok,borrow,formalRoots,origins,nil]

end Vive.Core.Typing
