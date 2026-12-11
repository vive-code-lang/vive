-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Package.Manifest.Declarations
import ViveProofs.Effects.Package.Locals

/-! The initial scope consists of successfully decoded external
    interfaces. Every retained owner has an originating logical header. -/
namespace ViveProofs.Effects.Package.Manifest
open Vive.Surface.Package
open Vive.Surface.Package.Manifest (dependencies)
open ViveProofs.Surface.Rewrite (Ordered)
open Vive.Core.Result (bind_ok)
open Std (HashMap)

def Archived (docs : List Lean.Json) (m : Interface) := ∃ j ∈ docs, Interface.fromApi j = .ok m

private theorem fold {docs : List Lean.Json}
    (run : docs.foldlM (fun (s : Scope) j => do return s.add (←Interface.fromApi j) false) base = .ok out) :
    ∃ modules, Ordered (fun j m => Interface.fromApi j = .ok m) docs modules ∧
      out = modules.foldl (fun s m => s.add m false) base := by
  induction docs generalizing base with
  | nil => cases run; exact ⟨[],by simp [Ordered],rfl⟩
  | cons j js ih =>
    obtain ⟨_,step,run⟩ := bind_ok run
    obtain ⟨m,decl,step⟩ := bind_ok step
    cases step
    obtain ⟨ms,order,eq⟩ := ih run
    exact ⟨m::ms,Ordered.cons.mpr ⟨decl,order⟩,eq⟩

theorem imported (pass : dependencies docs = .ok dep) :
    ∃ modules, Ordered (fun j m => Interface.fromApi j = .ok m) docs modules ∧
      dep = modules.foldl (fun s m => s.add m false) {} := fold pass

theorem coherent (pass : dependencies docs = .ok dep) : Coherent dep := by
  obtain ⟨ms,_,rfl⟩ := imported pass
  exact Coherent.empty.group ms false

theorem enrolled_owner (xs : List Interface)
    (hit : Known (xs.foldl (fun scope m => scope.add m local_) base) owner) :
    owner ∈ xs ∨ Known base owner := by
  induction xs generalizing base with
  | nil => exact .inr hit
  | cons m ms ih =>
    rcases ih hit with tail_ | self_
    · exact .inl (.tail _ tail_)
    change (base.modules.insert m.origin m)[owner.origin]? = some owner at self_
    rw [HashMap.getElem?_insert] at self_
    split at self_
    · cases Option.some.inj self_
      exact .inl (.head _)
    · exact .inr self_

theorem archive (pass : dependencies docs = .ok dep) (known : Known dep m) : Archived docs m := by
  obtain ⟨xs,order,rfl⟩ := imported pass
  rcases enrolled_owner xs known with here | empty
  · obtain ⟨j,src,pass⟩ := order.arrays.mem_right (by simpa using here)
    exact ⟨j,by simpa using src,pass⟩
  · simp [Known] at empty

end ViveProofs.Effects.Package.Manifest
