-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Expressions.History.Process

/-! A provider can change its state representation while retaining
    each response. Projecting the host along this map preserves every
    infinite path. Recording just replies suffices for may-divergence. -/
namespace ViveProofs.Expressions.History
open Vive.Core Reference Vive.Compiler.Correspondence
open Progress (Tape count bump Allowed Records)
open Vive.Analysis (Infinite)

def Sends (f : σ → τ) (o : Provider.Oracle σ) (u : Provider.Oracle τ) :=
  ∀ {leaf args mem a out b}, o leaf args mem a out b → u leaf args mem (f a) out (f b)

namespace Process
variable {f : σ → τ} (m : Process α)

theorem map (good : Sends f first second) (h : m.diverges first x a) : m.diverges second x (f a) := by
  apply Progress.project (original := next m.rule second) (drop := fun (x,t) => (x,f t)) (replay := next m.rule first) _ h
  rintro ⟨u,s⟩ ⟨v,t⟩ move
  obtain ⟨e,how,permitted⟩ := m.decompose.mp move
  refine m.decompose.mpr ⟨e,how,?_⟩
  cases e with
  | none => exact congrArg f permitted
  | some _ => exact good permitted

theorem replies_only {o : Provider.Oracle σ} :
    m.diverges o x a ↔ ∃ t, m.diverges (Progress.resolve o t) x (a,0) := by
  constructor
  · intro d
    obtain ⟨t,h⟩ := m.observed.mp d
    have ok : Sends id (replay o t) (Progress.resolve o (replies t)) := fun h => as_response h
    exact ⟨replies t,m.map (f := id) (first := replay o t) (second := Progress.resolve o (replies t)) ok (m.precise.mp h).1⟩
  · rintro ⟨t,h⟩
    have ok : Sends Prod.fst (Progress.resolve o t) o := fun h => h.1
    exact m.map (f := Prod.fst) (first := Progress.resolve o t) (second := o) ok h

end Process

end ViveProofs.Expressions.History
