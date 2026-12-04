-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Admission.Dynamic.External.Original

namespace ViveProofs.Scheduling.Admission.Dynamic.External
open Vive.Core Reference

open Interleaving
variable {p : Checked} {original other : Poller σ}

theorem Supplies.restore (law : Supplies p names (driver other) other) (eq : immediate original = immediate other) :
    Supplies p names (driver original) original where
  linked := driver.linked _
  words := by rw [eq]; exact law.words
  replies := by
    intro n m q loc native args mem x out y run ok
    apply law.replies n m q loc native args mem x out y _ ok
    obtain ⟨_,leaf⟩ := Option.isSome_iff_exists.mp native
    have sel : Machine.findProc p n = .ok q := by rw [Machine.findProc,loc]
    rw [driver.linked _ sel leaf] at run ⊢
    change immediate other _ _ _ _ _ _
    rwa [←eq]

open Vive.Core.Native.ScalarC.Hosted (Catalog Ports arguments)
open Vive.C.Scalar.Foreign (Words)
namespace WordService
variable {frames : Native.ScalarC.Hosted.Catalog} {ps : Ports}

abbrev Generated (σ : Type) := Option (Bool × (Nat → UInt64)) × σ
abbrev Fallible (σ : Type) := String → Words → σ → Result (Generated σ)

def applyWords (ps : Ports) (args : Slots) (m : Memory) (r : Generated σ) :=
  ((r.1.map (answer ps)).map (commit ps args m),r.2)

theorem bound_call (hit : frames name = some ps) (g : Generator σ) :
    build frames g (.external name) args m x = .ok (applyWords ps args m (g name (arguments ps args) x)) := by
  simp [build,poll,fill,hit,applyWords]

def fallible (frames : Catalog) (g : Fallible σ) : Poller σ
  | .external name,args,m,x => match frames name with
    | none => .ok (none,x)
    | some ps => (g name (arguments ps args) x).map (applyWords ps args m)
  | _,_,_,x => .ok (none,x)

def suspended (g : Fallible σ) : Generator σ := fun n args h => (g n args h).toOption.getD (none,h)

theorem postponed_call (g : Fallible σ) : postponed (fallible frames g) = build frames (suspended g) := by
  funext key args m x
  cases key <;> try rfl
  case external name =>
    cases ps_ : frames name
    · simp [postponed,fallible,build,poll,ps_]
    · rename_i ps
      rw [bound_call ps_]
      simp only [postponed,fallible,ps_,suspended]
      cases g name (arguments ps args) x <;> rfl

theorem compliant (h : covers frames p) (g : Fallible σ) :
    Supplies p names (driver (fallible frames g)) (fallible frames g) := by
  apply Supplies.restore (realizes h (suspended g))
  rw [←postponed_call,same_reply]

theorem compatible (c : Workers src p name target nominal) (input : c.Admissible xs) (alone_ : alone p)
    (g : Fallible σ) : c.Compatible xs (fallible frames g) := by
  rw [Workers.Compatible,postponed_call]
  exact c.single_service input alone_ _

end WordService

end ViveProofs.Scheduling.Admission.Dynamic.External
