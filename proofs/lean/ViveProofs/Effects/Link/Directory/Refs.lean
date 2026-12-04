-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Effects.Link.Directory.Keys
import ViveProofs.Effects.Environment.Declarations.Values

/-! Type references after qualification. A generic parameter
    shadows a nominal domain within its own signature. Result
    components are qualified individually. -/
namespace ViveProofs.Effects.Link.Directory
open Vive.Surface
open Vive.Surface.Resolve

open Environment.Declarations (syntaxType)
open Vive.Core.Result (bind_ok)

def reshape (key : String → String) : Ty → Ty
  | .named n => .named (key n)
  | .result x y => .result (reshape key x) (reshape key y)
  | t => t

theorem reference (binders : Matches s u) (read : typeRef (Names.collect g) s t = .ok r) :
    syntaxType r = reshape (nominal g u) (syntaxType t) := by
  cases t with
  | named name =>
    obtain ⟨_,next,last⟩ := bind_ok read
    cases Except.ok.inj last
    exact congrArg Ty.named (type_name binders next)
  | host name => cases read; rfl
  | result ok err =>
    obtain ⟨_,good,last⟩ := bind_ok read
    obtain ⟨_,bad,last⟩ := bind_ok last
    cases Except.ok.inj last
    simp [syntaxType,reshape,type_name binders good,type_name binders bad]

theorem local_ref (binders : Matches s u) (read : scopedTypeRef (Names.collect g) s ps t = .ok r) :
    syntaxType r = reshape (localType g u (ps.toList.map Token.text)) (syntaxType t) := by
  cases t with
  | named name =>
    obtain ⟨_,next,last⟩ := bind_ok read
    cases Except.ok.inj last
    exact congrArg Ty.named (binder binders next)
  | host name => cases read; rfl
  | result ok err =>
    obtain ⟨_,good,last⟩ := bind_ok read
    obtain ⟨_,bad,last⟩ := bind_ok last
    cases Except.ok.inj last
    simp [syntaxType,reshape,binder binders good,binder binders bad]

theorem optional {f : α → Except String β} {extract : β → γ} {compute : α → γ}
    (each : ∀ x y, f x = .ok y → extract y = compute x) {x : Option α} (read : x.mapM f = .ok y) :
    y.map extract = x.map compute := by
  cases x
  · cases read; rfl
  obtain ⟨_,ok,done_⟩ := bind_ok read
  cases Except.ok.inj done_
  exact congrArg some (each _ _ ok)

def inside (g : ModuleGraph) (u : UnitSource) (ps : Array Token) := reshape (localType g u (ps.toList.map Token.text))

theorem type_slot (binders : Matches s u) {t : Option TypeRef} (read : t.mapM (scopedTypeRef (Names.collect g) s ps) = .ok r) :
    r.map syntaxType = (t.map syntaxType).map (inside g u ps) := by
  rw [Option.map_map]
  exact optional (fun _ _ ok => local_ref binders ok) read

end ViveProofs.Effects.Link.Directory
