-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.Transfers.Windows
import Vive.Core.Native.Arguments
import Vive.Core.Result.Lists

namespace Vive.Core.Native
namespace Argument

def window (a : Argument) : Option (CallWindow × Bool) :=
  match a.passing with | .window w _ g => some (w,g) | _ => none

def byValue (a : Argument) : Bool :=
  match a.passing with | .value => true | .window _ v _ | .readOnly v => v | _ => false

theorem writes_plain (a : Argument) (direct : a.writes = true) : a.window = none := by
  cases h : a.passing <;> simp [writes,window,h] at *

/-- For equal types, linked choice can use the callee's value bit directly. -/
theorem plainValue_iff (formal : Slot) :
    (wholeArgument views value repeated i formal formal.ty).passing = .value ↔ value = true := by
  have same (t : Ty) : t.reborrowsAs t = false := by
    unfold Ty.reborrowsAs Ty.sharedView?
    split <;> simp
  cases value <;> simp [wholeArgument,same]
  split
  · simp
  · split <;> simp

end Argument
namespace Transfers

def sourceType (caller : CheckedProc) (i : Nat) : Result Ty :=
  match caller.decl.slots[i]? with
  | some slot => .ok slot.ty
  | none => .error "missing source slot"

private theorem pairArguments_eq (xs : List Nat) (ys : List Slot)
    (f : Nat → Nat → Slot → Result Argument) :
    pairArguments xs ys f = (xs.zip ys).zipIdx.mapM (fun ((i,s),j) => f j i s) := by
  let atPos := fun ((i,s),j) => f j i s
  have go (xs : List Nat) (ys : List Slot) (plan : Array Argument) :
      pairArguments.go f xs ys plan =
        (((xs.zip ys).zipIdx plan.size).mapM atPos).map (plan.toList ++ ·) := by
    induction xs generalizing ys plan with
    | nil => simp [pairArguments.go,Except.map,pure,Except.pure]
    | cons i xs ih =>
      cases ys with
      | nil => simp [pairArguments.go,Except.map,pure,Except.pure]
      | cons s ys =>
        simp only [pairArguments.go,List.zip_cons_cons,List.zipIdx_cons,List.mapM_cons]
        cases h : f plan.size i s <;> simp [atPos,h,bind,Except.bind,ih,Except.map]
        split <;> rfl
  have same (r : Result (List Argument)) : r.map (fun x => x) = r := by cases r <;> rfl
  simpa [pairArguments,atPos,same] using go xs ys #[]

structure Layout (xs : List Nat) (ws : List CallWindow) (plan : List Argument) : Prop where
  size : plan.length = xs.length
  place : ∀ j : Nat, ∀ a, plan[j]? = some a →
    xs[j]? = some a.slot ∧ a.window = (ws.find? (·.position == j)).map fun w => (w,w.needsBounds xs ws)

/-- Successful emission with the checked arity preserves every actual
    place, formal type, ABI mode, window and guard decision in order. -/
theorem layout (prepared : arguments types views values formals xs ws = .ok plan)
    (arity : xs.length = formals.length) :
    Layout xs ws plan ∧ ∀ j : Nat, ∀ a, plan[j]? = some a →
      (formals[j]?).map (fun s => s.ty) = some a.ty ∧ a.byValue = values.contains j := by
  simp only [arguments,Analysis.withMembers,withRepeatedSlots,pairArguments_eq] at prepared
  have count : plan.length = xs.length := by simpa [arity] using Result.mapM_length prepared
  have each (j : Nat) (a : Argument) (hit : plan[j]? = some a) :
      (xs[j]? = some a.slot ∧ a.window = (ws.find? (·.position == j)).map fun w => (w,w.needsBounds xs ws)) ∧
      (formals[j]?).map (fun s => s.ty) = some a.ty ∧ a.byValue = values.contains j := by
    obtain ⟨pair,row,made⟩ := Result.mapM_source prepared hit
    obtain ⟨inside,h⟩ := List.getElem?_eq_some_iff.mp row
    simp only [List.getElem_zipIdx,List.getElem_zip,Nat.zero_add] at h
    rw [←h] at made
    have bound : j < xs.length := by simpa [←arity] using inside
    rw [getElem?_pos xs j bound,getElem?_pos formals j (arity ▸ bound)]
    simp only [CallWindows.get_eq _ _ bound] at made
    cases w : ws.find? (·.position == j) <;> simp only [w,pure,Except.pure,bind,Except.bind] at made
    · obtain ⟨ty,_,made⟩ := Result.bind_ok made
      simp only [wholeArgument] at made
      split at made <;> cases Except.ok.inj made
      · simp [Argument.window,Argument.byValue]
      · split
        · rename_i yes
          exact ⟨⟨rfl,rfl⟩,rfl,yes.symm⟩
        · rename_i no
          split <;> exact ⟨⟨rfl,rfl⟩,rfl,(Bool.eq_false_iff.mpr no).symm⟩
    · cases Except.ok.inj made
      exact ⟨⟨rfl,rfl⟩,rfl,rfl⟩
  exact ⟨⟨count,fun j a h => (each j a h).1⟩,fun j a h => (each j a h).2⟩

theorem Layout.arg {j : Nat} (ok : Layout xs ws plan) (arg : xs[j]? = some i) :
    ∃ a, plan[j]? = some a ∧ a.slot = i := by
  obtain ⟨inside,_⟩ := List.getElem?_eq_some_iff.mp arg
  have room : j < plan.length := ok.size.symm ▸ inside
  have found := getElem?_pos plan j room
  exact ⟨_,found,Option.some.inj ((ok.place _ _ found).1.symm.trans arg)⟩

theorem Layout.plain (ok : Layout xs ws plan) (at_ : plan[j]? = some a) (plain : a.window = none) :
    ∀ w ∈ ws, w.position ≠ j := by
  have h := (ok.place _ _ at_).2
  cases find : ws.find? (·.position == j) with
  | none => simpa using List.find?_eq_none.mp find
  | some w => simp [find,plain] at h

theorem Layout.window {j : Nat} {guard : Bool} (ok : Layout xs ws plan) (at_ : plan[j]? = some a)
    (picked : a.window = some (w,guard)) :
    w ∈ ws ∧ w.position = j ∧ guard = w.needsBounds xs ws := by
  have h := (ok.place _ _ at_).2
  cases find : ws.find? (·.position == j) <;> simp [find,picked] at h
  obtain ⟨rfl,rfl⟩ := h
  exact ⟨List.mem_of_find?_eq_some find,by simpa using List.find?_some find,rfl⟩

private theorem uniqueWindow {ws : List CallWindow} (unique : (ws.map (·.position)).Nodup)
    (used : w ∈ ws) : ws.find? (·.position == w.position) = some w := by
  induction ws with
  | nil => cases used
  | cons v ws ih =>
    rcases List.mem_cons.mp used with rfl | member
    · simp
    obtain ⟨only,tail⟩ := List.nodup_cons.mp unique
    have different : v.position ≠ w.position := fun same => only (List.mem_map.mpr ⟨w,member,same.symm⟩)
    simpa [List.find?_cons,different] using ih tail member

theorem Layout.cover (ok : Layout xs ws plan) (unique : (ws.map (·.position)).Nodup)
    (used : w ∈ ws) (bound : w.position < xs.length) :
    ∃ a ∈ plan, a.slot = xs[w.position]! ∧ a.window = some (w,w.needsBounds xs ws) := by
  obtain ⟨a,at_,slot⟩ := ok.arg (getElem?_pos xs _ bound)
  refine ⟨a,List.mem_of_getElem? at_,?_,?_⟩
  · rw [getElem!_pos xs _ bound]; exact slot
  · rw [(ok.place _ _ at_).2,uniqueWindow unique used]; rfl

end Transfers
end Vive.Core.Native
