-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Typing.Loans.Projection

/-! The stored descriptors of a single-anchor carrier descend from
    the descriptor in its live parent slot. A moved payload retains
    this property while its parent is accessible. -/
namespace Vive.Core.Reference.Typed.Loans.Stored
open Typing
open FrameOccupancy.Composition (Attached Shaped layout descriptor)
variable {g : Env} {f : Frame} {s : Slots} {i j : Nat}

def tracks (names : List String) : Ty → Bool
  | .named n _ => names.contains n
  | _ => false

theorem tracks_empty (ty : Ty) : tracks [] ty = false := by cases ty <;> rfl

theorem owned {ty : Ty} (h : tracks names ty) : ty.isLoan = false := by cases ty <;> first | rfl | contradiction
theorem nonwindow {ty : Ty} (h : tracks names ty) : ty.isWindow = false := by cases ty <;> first | rfl | contradiction

def Carries (g : Env) (f : Frame) (s : Slots) (i : Nat) :=
  ∀ j, readType (g.ty j) → g.roots i = some (.exact j none) → f[i]? = some (.borrowed j) → ∀ v, s[i]! = some v → Attached s[j]! v

def Carriers (names : List String) (g : Env) (f : Frame) (s : Slots) :=
  ∀ i, tracks names (g.ty i) → Carries g f s i

theorem Carriers.empty : Carriers [] g f s := fun _ h => by rw [tracks_empty] at h; contradiction

theorem Carriers.weaken (h : Carriers names g f s) (fit : Fits g f next) : Carriers names g next s := by
  intro i marked j read origin link
  obtain same | uncertain | shared := fit.get i
  · apply h i marked j read origin
    rw [link] at same
    cases old : f[i]? <;> simp only [old,Option.getD_some,Option.getD_none] at same
    · contradiction
    · exact congrArg some same
  · rw [link] at uncertain
    have bad := uncertain.2.1
    contradiction
  have loan : (g.ty i).isLoan := shared.2.1
  rw [owned marked] at loan
  contradiction

theorem Carriers.retire (h : Carriers names g f s) : Carriers names g (Typing.retire g f op) s := by
  intro i marked j read origin slot
  have same := unretired (f:=f) (op:=op) (i:=i) (g:=g) (by simp [returnedWindows,nonwindow marked])
  exact h i marked j read origin (same.symm.trans slot)

theorem sourced {i j : Nat} (slot : f[i]? = some (.borrowed j)) : j ∈ parents f i := by
  simp [parents,slot,SlotState.parents,LoanOrigin.roots]

theorem shaped [Resources] {ty : Ty} (read : readType ty) (kind : Shaped rs (layout rs ty) value) : descriptor value := by
  cases ty <;> try contradiction
  all_goals cases kind; rfl

theorem reaches {roots : List Nat} (links : Links g f s) (scope : Supported g s base roots)
    (path : CoveredBy (fun i => (g.ty i).isLoan) f roots i) (outside : i ∉ roots) (kind : readType (g.ty i))
    (live : s[i]! = some value) : Projected base value := by
  have edges : parents f i ≠ [] ∧ ∀ j ∈ parents f i, CoveredBy (fun j => (g.ty j).isLoan) f roots j := by
    cases path with
    | named mem => contradiction
    | projection _ hit sub => simpa [parents,hit,SlotState.parents,LoanOrigin.roots] using sub
    | choices _ hit sub =>
      simpa [parents,hit,SlotState.parents,LoanOrigin.roots] using sub
  exact links i kind edges.1 _ live base (fun j mem => links.covered scope (edges.2 j mem))

theorem attached (links : Links g f s) (ancestor : readType (g.ty j)) (kind : readType (g.ty i)) (distinct : j ≠ i)
    (path : CoveredBy (fun i => (g.ty i).isLoan) f [j] i) (live : s[i]! = some value) : Attached s[j]! value := by
  have scope : Supported g s (fun base => s[j]! = some base) [j] := by
    intro n mem
    cases List.mem_singleton.mp mem
    exact ⟨read_loan ancestor,fun _ _ held => .inl held⟩
  obtain ⟨parent,held,edge⟩ := reaches links scope path (by simpa using distinct.symm) kind live
  exact .projected held edge

end Vive.Core.Reference.Typed.Loans.Stored
