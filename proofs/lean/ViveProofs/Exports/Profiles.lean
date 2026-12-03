-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Exports.Target
import Vive.Compiler.Rendered.Profiles
import ViveProofs.Renderer.Profiles.Wrapped

/-! Compare public results across the selected profiles and transport
    the source meaning through the common wrapper and its guards. -/
namespace ViveProofs.Exports.Profiles
open Vive.Core Reference
open Vive.C.Scalar
open Vive.C.Scalar.Preprocessor (Macros speed)
open Vive.Compiler.Rendered.Profiles (Public PublicHosted)
open Vive.C.Scalar.Foreign (Service responses)
open Native.ScalarC.Hosted (Supplies catalog)

abbrev Closed (strategy : Vive.C.Scalar.Profiles.Family) (s : Surface.Selected input src registry root) (r : Request) := Public strategy s.graph root (r.emit input root)
abbrev Open (strategy : Vive.C.Scalar.Profiles.Family) (s : Surface.Selected input src registry root) (r : Request) := PublicHosted strategy s.graph root (r.emit input root)

def call (c : Public strategy p root action) (macros : Macros) (xs : List Int) (dst : Nat) (caller : Store) (n : Nat) :=
  Target.call macros action c.cold.call.text
    (if speed macros then c.other.body.text else c.cold.call.image.definition.text) xs dst caller n

abbrev Covers (strategy : Vive.C.Scalar.Profiles.Family) (a : Adapter) (args : List Int) :=
  ∀ {hs cs : List String} {h c : Worker}, Vive.C.Scalar.Profiles.Units (strategy hs) hs cs → (strategy hs).Pair h c →
    Renderer.Profiles.FitsWrapper hs cs h c a args

theorem returns (c : Public strategy p root action) (macros : Macros)
    (covers : Covers strategy c.cold.call.adapter xs) :
    (∃ n, call c macros xs dst caller n = .returned ok out) ↔
      ∃ n, Artifact.run c.cold xs dst caller n = .returned ok out := by
  cases flags : speed macros
  · simp only [call,flags,Bool.false_eq_true,↓reduceIte,Target.call,Renderer.Shared.export_eq,Target.produced flags c.cold.emitted,
      (Artifact.physical c.cold).returns]
  simp only [call,flags,↓reduceIte,Target.call,Renderer.Shared.export_eq,Target.produced flags c.other.produced,Artifact.isolated,
    ← (Renderer.Control.public_ _ _).returns]
  simp only [runExport,c.cold.call.parsed,c.other.body.parsed,c.cold.call.image.definition.parsed]
  exact Renderer.Profiles.wrapper (covers c.other.units c.other.pair)

theorem served (c : PublicHosted strategy p root action) (macros : Macros) (service : Service σ)
    (covers : Covers strategy c.cold.call.adapter xs) :
    (∃ n, Target.serviceCall macros action service xs dst caller n start = (.returned ok out,final)) ↔
      ∃ n, Hosted.run c.cold service xs dst caller n start = (.returned ok out,final) := by
  cases flags : speed macros
  · simp only [Target.serviceCall,Target.produced flags c.cold.emitted,Hosted.isolated,Renderer.Control.export_iff]
  simp only [Target.serviceCall,Target.produced flags c.other.produced,Hosted.isolated,← Renderer.Control.export_iff]
  apply Renderer.Profiles.public_ c.other.units (c.other.same.trans c.cold.call.last.symm) _ service
  intro wrap parsed h w match_
  simp only [c.cold.call.last,Option.bind,c.cold.call.parsed] at parsed
  cases Option.some.inj parsed
  exact covers c.other.units match_

private theorem observable {a b : Nat → Store → Prop} (eq : ∀ out, (∃ n, a n out) ↔ ∃ n, b n out) :
    (∃ n out, a n out ∧ hostResult dst ok out = bits) ↔ ∃ n out, b n out ∧ hostResult dst ok out = bits := by
  constructor
  · rintro ⟨n,out,done,r⟩
    obtain ⟨k,other⟩ := (eq out).mp ⟨n,done⟩
    exact ⟨k,out,other,r⟩
  · rintro ⟨n,out,done,r⟩
    obtain ⟨k,other⟩ := (eq out).mpr ⟨n,done⟩
    exact ⟨k,out,other,r⟩

variable {s : Surface.Selected input src registry root} {r : Request}

theorem source_iff (c : Closed strategy s r) (bound : Carriers c.cold.call.inputs xs)
    (good : valid c.cold.call.inputs xs) (dstReady : Writable c.cold.call.adapter.result dst caller) (macros : Macros)
    (covers : Covers strategy c.cold.call.adapter xs) :
    (∃ n out, call c macros xs dst caller n = .returned ok out ∧ hostResult dst ok out = bits) ↔
      Answer s.whole.meaning root policy (Exports.arguments c.cold.call.inputs xs) m c.cold.call.inputs.length ok bits := by
  have runs (out : Store) := returns (xs := xs) (dst := dst) (caller := caller) (ok := ok) (out := out) c macros covers
  rw [observable runs]
  simpa only [Answer,AnswerWith,Specification.completed_iff s.whole] using Artifact.selected_iff c.cold bound good dstReady

theorem hosted_iff (c : Open strategy s r) (host : Supplies (catalog s.graph) (responses service))
    (bound : Carriers c.cold.call.inputs xs) (good : valid c.cold.call.inputs xs)
    (dstReady : Writable c.cold.call.adapter.result dst caller) (macros : Macros)
    (covers : Covers strategy c.cold.call.adapter xs) :
    (∃ n out, Target.serviceCall macros (r.emit input root) service xs dst caller n start = (.returned ok out,final) ∧
      hostResult dst ok out = bits) ↔
      AnswerWith (Hosted.serviceOracle s.graph service) start final s.whole.meaning root policy
        (Exports.arguments c.cold.call.inputs xs) m c.cold.call.inputs.length ok bits := by
  have runs (out : Store) := served (xs := xs) (dst := dst) (caller := caller) (ok := ok) (out := out)
    (start := start) (final := final) c macros service covers
  rw [observable runs]
  simpa only [Hosted.Returns,AnswerWith,Specification.completed_iff s.whole] using Hosted.selected_iff c.cold host bound good dstReady

end ViveProofs.Exports.Profiles
