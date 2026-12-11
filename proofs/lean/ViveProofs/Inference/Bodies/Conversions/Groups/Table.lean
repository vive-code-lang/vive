-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Bodies.Conversions.Groups.Decision
import ViveProofs.Inference.Bodies.Output.Frontend

/-! The published type table retains the shared
    solver's principal positions. Every selected
    source typing has exactly that table. -/
namespace ViveProofs.Inference.Bodies.Conversions.Groups
open Vive.Surface Vive.Surface.Elaboration Unification

open Headers (Schema)
open Setup (Answer Environments)
open Checking (Policies)
open Output (Contracts ofEnv)
open Inference.Templates (schema schemes)

theorem all : (∃ hs ds, Joint law w ws hs ds) ↔ ∀ a ∈ ws, ∃ hs ds, law a w hs ds := by
  induction ws with
  | nil => simp [empty]
  | cons a as ih =>
    rw [List.forall_mem_cons,←ih]
    constructor
    · rintro ⟨_,_,h⟩
      cases h with | cons x y => exact ⟨⟨_,_,x⟩,_,_,y⟩
    · rintro ⟨⟨_,_,x⟩,_,_,y⟩;exact ⟨_,_,.cons x y⟩

def Typing (s : Schema) (ws : Array Work) (answer : Answer) := Typed (Environments s answer) (script s ws)

theorem inhabited (h : valid s ws ans) : ∃ w, Typing s ws ans w :=
  let ⟨ds,⟨⟨w,init,possible_⟩,_⟩,_⟩ := h
  ⟨w,init,ds,possible_⟩

theorem Typing.member (h : Typing s ws ans w) (mem : a ∈ ws) : ∃ hs ds, coding s a w hs ds :=
  let ⟨_,_,opts,j,_⟩ := h
  all.mp ⟨opts,_,j⟩ a (Array.mem_toList.mpr mem)

theorem interpreted (record : Contracts ws (after s ws ans) fs) (mem : f ∈ fs)
    (world_ : Typing s ws ans w) : w.procedures f.decl.name.text = some (Output.returned f) := by
  obtain ⟨a,src,loc⟩ := record.aligned.original mem
  have key := Output.location_key loc
  obtain ⟨_,_,p,xs,found,_,_,ns,_⟩ := world_.member src
  rw [←key] at found
  have labels := record.labels a src f mem key
  have length_ : p.inputs.length = (Output.returned f).inputs.length := by
    simp [Output.returned,←Output.count ns,←labels]
  apply Output.positional found length_
  intro i t value
  exact (record.positions f mem i t).mp value w world_

structure Exact (s : Schema) (ws : Array Work) (ans : Answer) (out : CheckedModule) : Prop where
  valid : valid s ws ans
  policy : Policies s.env ws (before s ws ans)
  contracts : Contracts ws (after s ws ans) out.functions
  table : ∀ w, Typing s ws ans w ↔ w = ofEnv out.types

theorem checked (produced : Produces (workList units) env (schemes env units) ans)
    (inc : Output.Includes (schema units env) ans) (ok : checkPrepared units env ext pub = .ok out) :
    Exact (schema units env) (workList units) ans out := by
  obtain ⟨_,_,_,run,release⟩ := Output.checked_rows_from ok (fun h => (produced h).empty)
  have r := produced run
  have fields := Output.emits_contracts r.names r.positions run release
  have every {w} (h : Typing (schema units env) (workList units) ans w) : w = ofEnv out.types :=
    Output.assemble_world ok inc fields.aligned h.1 (fun _ m => interpreted fields m h)
  obtain ⟨v,h⟩ := inhabited r.admissible
  rw [every h] at h
  exact ⟨r.admissible,r.policy,fields,fun _ => ⟨every,fun eq => eq.symm ▸ h⟩⟩

theorem Exact.transfer (h : Exact s ws ans m) (eff : Vive.Surface.Effects.check m pub = .ok z)
    (same : Effects.Same z out) : Exact s ws ans out :=
  ⟨h.valid,h.policy,h.contracts.transfer ((Effects.admitted_bodies eff).trans same.bodies),by
    rw [Output.final_table eff same];exact h.table⟩

end ViveProofs.Inference.Bodies.Conversions.Groups
