-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Bodies.Conversions.DiscoveryRules.Profile
import ViveProofs.Inference.Bodies.Conversions.Groups.Conservative
import ViveProofs.Inference.Bodies.Replacements.Eligibility

/-! Every fact installed by private discovery holds
    throughout the raw group typings. Conversely,
    each forced scalar position is reported and
    eligible scalar holes are installed. -/
namespace ViveProofs.Inference.Bodies.Conversions.DiscoveryRules
open Vive.Surface Vive.Surface.Elaboration Unification

open Groups (script Raw before after)
open Setup (Declared Environments Known)
open Headers (specification declarations Schema)

def raw (s : Schema) (ws : Array Work) := Raw (Environments s (Declared s)) (script s ws)
def early (s : Schema) (ws : Array Work) := before s ws (Declared s)
def late (s : Schema) (ws : Array Work) := after s ws (Declared s)
def proposal (s : Schema) (ws : Array Work) := Headers.AnswerWith s (declarations ws) (early s ws)
def Compatible (s : Schema) (ws : Array Work) := ∃ w, raw s ws w

theorem family : Replacements.Family (resolver s) s ws = raw s ws := by
  funext w
  unfold Replacements.Family Replacements.BodiesOf raw Raw script Groups.language
  simp only [Groups.all,Array.mem_toList]
  rfl

theorem needs : Replacements.Needs (resolver s) s ws = early s ws := by
  unfold Replacements.Needs
  rw [family]
  rfl

theorem proposed : Replacements.Proposed (resolver s) s ws = proposal s ws := by
  unfold Replacements.Proposed proposal
  rw [needs]

theorem agrees (h : Replacements.Bounds (resolver s) s ws ans) : Groups.Conservative s ws ans (Declared s) := by
  funext w; apply propext
  constructor
  · exact fun ⟨t,b⟩ => ⟨h.retains t,b⟩
  · intro g
    have typed_ : raw s ws w := g
    rw [←family] at typed_
    exact ⟨h.permits typed_,g.2⟩

theorem compatible (h : Groups.valid s ws (Declared s)) : Compatible s ws := by
  obtain ⟨w,hw,ds,hs,b,_⟩ := Groups.inhabited h
  exact ⟨w,hw,hs,ds,b⟩

variable {ws : Array Work} {ts : Headers.Templates} {env : TypeEnv}
variable (prep : prepare ws env ext ts = .ok checker) (src : Plain (specification ws env ts) ws)
include prep src

theorem scalar_iff (base : Compatible (specification ws env ts) ws) (scalar : env.isScalar t)
    (ref : Headers.reference checker.problem a = some i) :
    Discovery.Report (PrivateInputs.discover checker.problem (declarations ws)) i t ↔ early (specification ws env ts) ws a t := by
  rw [←needs]
  apply Replacements.scalar_with prep (covers prep src) _ scalar ref
  rw [family]; exact base

variable (read_ : privateInputs (declarations ws) checker.problem = .ok () z)
include read_

theorem installed_scalar (base : Compatible (specification ws env ts) ws) (scalar : env.isScalar t) :
    Known z a t ↔ proposal (specification ws env ts) ws a t := by
  rw [←proposed]
  apply Replacements.installed_with prep (covers prep src) read_ _ scalar
  rw [family]; exact base

theorem conservative : Groups.Conservative (specification ws env ts) ws (Known z) (Declared (specification ws env ts)) :=
  agrees (Replacements.bounded prep (covers prep src) read_)

theorem policies (scalars : Checking.Scalars env) (views : Replacements.AnnotatedViews ws) (base : Compatible (specification ws env ts) ws)
    (policy : Checking.Policies env ws (early (specification ws env ts) ws)) : Checking.Policies env ws (Known z) := by
  rw [←needs] at policy
  apply Replacements.policies_with prep (covers prep src) read_ scalars views _ src.1.distinct policy
  rw [family];exact base

end ViveProofs.Inference.Bodies.Conversions.DiscoveryRules
