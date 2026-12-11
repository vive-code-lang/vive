-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Packages.Refinements.Interface
import Vive.Core.Reference.Typing.Arguments

namespace ViveProofs.Packages.Refinements
open Vive.Core Vive.Compiler.Package

open Reference
open Refinement (Contracts)
open Optimization.WordFacts.Physical (has_iff)

def carriers (s : Slots) := s.map fun v => match v with
  | some (.word w) => some w
  | _ => none

theorem carrier (s : Slots) (i : Nat) : (carriers s)[i]?.join = words s i := by
  apply Option.ext
  intro w
  change (carriers s)[i]?.join = some w ↔ words s i = some w
  rw [gets,has_iff]
  cases h : s[i]? with
  | none => simp [carriers,h]
  | some x =>
    cases x with
    | none => simp [carriers,h]
    | some v => cases v <;> simp [carriers,h]

def Valid (rules : Contracts) (name edge : String) (s : Slots) :=
  ∀ r, Listed rules name edge r → r.accepts (carriers s)

theorem Valid.bounded (valid : Valid rules name edge s) : Domain rules name edge s := by
  intro r listed
  simpa only [carrier] using ((admitted r _).mp (valid _ listed)).1

def live (d : Proc) (edge : String) : Slot → Bool :=
  if edge == "entry" then Slot.live else d.liveOnExit (edge == "ok")

def placed (d : Proc) (r : WordContract) := (d.args[r.slot]?).any fun a => a.ty == .word && live d r.when a

def layout (rules : Contracts) (q : CheckedProc) :=
  (rules[q.decl.name]?).all (fun c => c.ranges.all (placed q.decl))

theorem assigned {q : CheckedProc} (slots : layout rules q) (listed : Listed rules q.decl.name edge r) :
    ∃ a, q.decl.args[r.slot]? = some a ∧ a.ty = .word ∧ live q.decl edge a := by
  obtain ⟨c,hit,here,site⟩ := listed
  simp only [layout,hit,Option.all_some] at slots
  have ok := List.all_eq_true.mp slots r here
  cases h : q.decl.args[r.slot]? <;> simp [placed,site,h] at ok
  exact ⟨_,rfl,ok⟩

theorem Domain.full {q : CheckedProc} (bounded : Domain rules q.decl.name edge s)
    (places : layout rules q) (available : @Typed.Parameters Resources.unrestricted records q.decl (live q.decl edge) s) :
    Valid rules q.decl.name edge s := by
  intro r listed
  obtain ⟨a,has,ty,alive⟩ := assigned places listed
  obtain ⟨v,here,typed⟩ := (available _ _ has).get alive
  rw [ty] at typed
  cases typed
  rename_i w
  have val : words s r.slot = some w := by
    rw [gets,has_iff]
    rw [CallInventory.value_eq_join] at here
    cases h : s[r.slot]? <;> simp [h] at here
    rw [here]
  rw [admitted]
  simp only [carrier]
  exact ⟨bounded _ listed,fun _ => Option.isSome_iff_exists.mpr ⟨w,val⟩⟩

theorem input {q : CheckedProc} (x : @FrameOccupancy.Composition.Inputs Resources.unrestricted records q.decl a) :
    @Typed.Parameters Resources.unrestricted records q.decl (live q.decl "entry") a :=
  Typed.input_parameters x

theorem output {q : CheckedProc} (x : FrameOccupancy.Composition.Outputs records q.decl a ok s) :
    @Typed.Parameters Resources.unrestricted records q.decl (live q.decl (direction ok)) s := by
  cases ok <;> exact Typed.output_parameters x

end ViveProofs.Packages.Refinements
