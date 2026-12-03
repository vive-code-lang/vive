-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Floating.Hosted.Step

/-!
# Matching finite executions of a mixed graph with numeric providers

A completed source execution and a completed C trace are paired
in both directions, including the final host state. Every active
transition preserves Core memory and the typed stack invariant.
At the root’s return the C objects represent the logical result
slots. A checked forward budget bounds the length of any trace
even for a host that can refuse or omit an ordinary response.
-/

namespace ViveProofs.Renderer.Floating.Hosted

open Vive.Core Reference Machine
open Native.FloatingC.Hosted (Image)
open Vive.C.Floating.Program (State)
open Group (Situated Here)

abbrev Trace (u : Vive.C.TranslationUnit) (platform : Vive.C.Floating.Platform) (host : Environment p σ) :=
  Vive.C.Floating.Hosted.Trace u.definitions platform host.toServices
abbrev Execution (p : Checked) (policy : RunPolicy) (host : Environment p σ) :=
  Provider.Execution p policy host.serve

variable {p : Checked} {u : Vive.C.TranslationUnit} {img : Image p name sym u}

def ReturnedAt (img : Image p name sym u) (ok : Bool) (args : Slots) (store : Vive.C.Scalar.Store) :=
  ∃ pc : Nat, img.proc.code[pc]? = some (.ret ok) ∧ Here img.root pc args store

variable {host : Environment p σ}

theorem finish_trace (h : Trace u platform host n (.returned ok store) before dest after) :
    n = 0 ∧ dest = .returned ok store ∧ before = after := by
  cases h with
  | refl => exact ⟨rfl,rfl,rfl⟩
  | step first _ => exact first.elim

theorem forward (exec : Execution p policy host src stack mem before outcome_ heap after)
    (initial : Situated img cost src stack current) (model : Compatible img platform) :
    ∃ n ok slots store, outcome_ = .returned ok slots ∧ heap = mem ∧
      Trace u platform host n current before (.returned ok store) after ∧ ReturnedAt img ok slots store := by
  induction exec generalizing cost current with
  | stop final =>
    obtain ⟨_,step,match_⟩ := (match_step initial model).forward final
    cases match_ with
    | done ret here => exact ⟨_,_,_,_,rfl,rfl,.step step .refl,_,ret,here⟩
  | next first rest ih =>
    obtain ⟨_,step,match_⟩ := (match_step initial model).forward first
    cases match_ with
    | more here _ =>
      obtain ⟨_,_,_,_,rfl,rfl,trace,returned⟩ := ih here
      exact ⟨_,_,_,_,rfl,rfl,.step step trace,returned⟩

theorem reverse_of (trace : Trace u platform host n current before dest after) (final : dest = .returned ok store)
    (initial : Situated img cost src stack current) (model : Compatible img platform)
    (policy : RunPolicy) (mem : Memory) :
    ∃ slots, Execution p policy host src stack mem before (.returned ok slots) mem after ∧ ReturnedAt img ok slots store := by
  induction trace generalizing src stack cost with
  | refl => cases final; cases initial
  | step first rest ih =>
    obtain ⟨_,step,match_⟩ := (match_step (mem := mem) (policy := policy) initial model).reverse first
    cases match_ with
    | done ret here =>
      obtain ⟨_,end_,rfl⟩ := finish_trace rest
      cases end_.symm.trans final
      exact ⟨_,.stop step,_,ret,here⟩
    | more here _ =>
      obtain ⟨_,run,done⟩ := ih final here
      exact ⟨_,.next step run,done⟩

theorem reverse (trace : Trace u platform host n current before (.returned ok store) after)
    (initial : Situated img cost src stack current) (model : Compatible img platform)
    (policy : RunPolicy) (mem : Memory) :
    ∃ slots, Execution p policy host src stack mem before (.returned ok slots) mem after ∧ ReturnedAt img ok slots store :=
  reverse_of trace rfl initial model policy mem

theorem positive (here : Situated img cost src stack cur) (fwd : img.Forward) : 0 < cost := by
  cases here with
  | live active _ =>
    have := Group.positive fwd active.member active.here
    omega

theorem length_le (trace : Trace u platform host n cur before dest after) (here : Situated img cost src stack cur)
    (model : Compatible img platform) (fwd : img.Forward) (policy : RunPolicy) (mem : Memory) : n ≤ cost := by
  induction trace generalizing cost src stack with
  | refl => exact Nat.zero_le _
  | step first rest ih =>
    have pos := positive here fwd
    obtain ⟨_,_,match_⟩ := (match_step (mem := mem) (policy := policy) here model).reverse first
    cases match_ with
    | done =>
      have := (finish_trace rest).1
      omega
    | more active drop =>
      have := drop fwd
      have := ih active
      omega

end ViveProofs.Renderer.Floating.Hosted
