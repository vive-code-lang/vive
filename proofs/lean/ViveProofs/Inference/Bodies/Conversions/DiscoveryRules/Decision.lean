-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Bodies.Conversions.DiscoveryRules.Before

/-! The initial private-input worklist and shared solve
    decide the source criterion. Contract policies
    read raw positions. Numeric requirements read
    positions after conversion defaults. -/
namespace ViveProofs.Inference.Bodies.Conversions.DiscoveryRules
open Vive.Surface Vive.Surface.Elaboration Unification

open Groups (Report)
open Setup (Declared Computes Known)
open Headers (declarations specification Schema LegalHeaders)
open Checking (Policies Scalars)
open Replacements (AnnotatedViews)

def Accepts (s : Schema) (ws : Array Work) (ext : Std.HashSet String) :=
  LegalHeaders ws s.env ext ∧ Policies s.env ws (early s ws) ∧ Groups.valid s ws (Declared s)

variable {ws : Array Work} {ts : Headers.Templates} {env : TypeEnv} (p : Plain (specification ws env ts) ws)
include p

theorem produces : Groups.Produces ws env ts (Declared (specification ws env ts)) := by
  rintro _ _ _ ⟨_,_,prep,load,ok⟩
  have ins := Setup.installation (Headers.prepared prep).catalog load
  exact (conservative prep p load).report (Groups.stages prep ins rfl (installed prep p load) ok)

theorem sound (run : Computes ws env ext ts rows out) : Accepts (specification ws env ts) ws ext := by
  have fields := produces p run
  obtain ⟨_,_,prep,_⟩ := run
  exact ⟨(Headers.prepare_iff ..).mp ⟨_,prep⟩,fields.policy,fields.admissible⟩

theorem shared_position (run : Computes ws env ext ts rows out) : Known out = late (specification ws env ts) ws :=
  (produces p run).positions

theorem disagreement (conflict : Conflict (possible (Setup.Environments (specification ws env ts) (Declared (specification ws env ts)))
    (Groups.script (specification ws env ts) ws)) i j t u) : ¬Computes ws env ext ts rows out :=
  fun ok => conflict.impossible (produces p ok).admissible

variable (scalar : Scalars env) (views : AnnotatedViews ws)
include scalar views

theorem complete (a : Accepts (specification ws env ts) ws ext) :
    ∃ rows out, Computes ws env ext ts rows out ∧ Known out = late (specification ws env ts) ws := by
  let s := specification ws env ts
  obtain ⟨legal,policy,checked⟩ := a
  obtain ⟨checker,z,prep,load⟩ := (Headers.setup_iff ws env ext ts).mpr legal
  have use := installed prep p load
  have ready := policies prep p load scalar views (compatible checked) policy
  have ins := Setup.installation (Headers.prepared prep).catalog load
  have made := Groups.built prep ins rfl use ready
  have admit : Groups.valid s ws (Known z) := (conservative prep p load).valid.symm ▸ checked
  obtain ⟨rows,out,ok⟩ := (Groups.solve_source prep ins rfl made).mpr admit
  have pass : Computes ws env ext ts rows out := ⟨checker,z,prep,load,ok⟩
  exact ⟨rows,out,pass,shared_position p pass⟩

theorem decision : (∃ rows out, Computes ws env ext ts rows out) ↔ Accepts (specification ws env ts) ws ext := by
  constructor
  · rintro ⟨_,_,h⟩;exact sound p h
  · intro a
    obtain ⟨rows,out,ok,_⟩ := complete p scalar views a
    exact ⟨rows,out,ok⟩

end ViveProofs.Inference.Bodies.Conversions.DiscoveryRules
