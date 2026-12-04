-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Bodies.Conversions.Groups.Table

/-! For a recognized private-input discovery profile
    or a wholly written signature table, the staged
    criterion uses just the source. Ordinary frontend
    admission exposes the unique selected typing. -/
namespace ViveProofs.Inference.Bodies.Conversions.Groups
open Vive.Surface Vive.Surface.Elaboration Unification

open Headers (Schema specification declarations LegalHeaders)
open Setup (Declared Computes)
open Inference.Templates (schema schemes)

inductive DiscoveryOf (s : Schema) (ws : Array Work) : Setup.Answer → Prop
  | written (explicit : Setup.Explicit s) : DiscoveryOf s ws (Declared s)
  | inferred (equations : Headers.Recognized s (declarations ws)) : DiscoveryOf s ws (Headers.Answer s (declarations ws))

theorem DiscoveryOf.supplies (src : DiscoveryOf (specification ws env ts) ws answer) : Headers.Supplies ws env ts answer := by
  cases src with
  | written h => exact h.supplies
  | inferred h => exact h.supplies

theorem DiscoveryOf.includes (src : DiscoveryOf s ws answer) : Output.Includes s answer := by
  cases src with
  | written _ => exact fun _ _ x => x
  | inferred _ => exact fun _ _ x => .inl x

def Supported (s : Schema) (ws : Array Work) (answer : Setup.Answer) :=
  DiscoveryOf s ws answer ∧ Source s ws answer

theorem decision (p : Supported (specification ws env ts) ws answer) (entry : Checking.Policies env ws answer) :
    (∃ rows out, Computes ws env ext ts rows out) ↔ LegalHeaders ws env ext ∧ valid (specification ws env ts) ws answer :=
  computes_iff p.1.supplies p.2 entry

theorem disagreement (p : Supported (specification ws env ts) ws answer)
    (conflict : Conflict (possible (Setup.Environments (specification ws env ts) answer)
      (script (specification ws env ts) ws)) i j t u) : ¬Computes ws env ext ts rows out :=
  rejected p.1.supplies p.2 conflict

theorem checkPrepared_table (ok : checkPrepared units env ext pub = .ok out)
    (p : Supported (schema units env) (workList units) answer) : Exact (schema units env) (workList units) answer out :=
  checked (produces p.1.supplies p.2) p.1.includes ok

theorem checkProgram_table (ok : checkProgram units imports = .ok out) :
    ∃ env, Elaboration.environment units imports = .ok env ∧ ∀ answer,
      Supported (schema units env) (workList units) answer → Exact (schema units env) (workList units) answer out := by
  obtain ⟨env,init,pass⟩ := Vive.Core.Result.bind_ok ok
  exact ⟨env,init,fun _ => checkPrepared_table pass⟩

theorem frontend (ok : Frontend.admit graph provider opts = .ok front) (ord : front.operations = none) :
    let us := front.linked.units
    ∃ env m, checkPrepared us env {} front.linked.publicDeclarations = .ok m ∧ ∀ answer,
      Supported (schema us env) (workList us) answer → Exact (schema us env) (workList us) answer front.checked := by
  obtain ⟨env,m,z,prep,eff,_,same_⟩ := Effects.ordinary_frontend ok ord
  exact ⟨env,m,prep,fun _ p => (checkPrepared_table prep p).transfer eff same_⟩

end ViveProofs.Inference.Bodies.Conversions.Groups
