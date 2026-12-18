-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Diagnostics.Editor.Projects.Refresh.Round
import ViveProofs.Diagnostics.Editor.Projects.Refresh.Dependencies

/-! A failed image originates in a checked package or a missing dependency. The exact refusal travels through the first failed dependency of each consumer. -/
namespace ViveProofs.Diagnostics.Editor
open Vive.Core

namespace Projects.Refresh
open Vive.Editor
open Returned

/-- The package check that raised an error and the exact transformation
    of that result before it entered a project image. -/
structure Complaint (spec : PackageInput) (texts : Overlay) (msg : String) where
  table : Table
  deps : List PackageImage
  start : IO.RealWorld
  failure : IO.RealWorld
  stop : IO.RealWorld
  reason : IO.Error
  inputs : Available table spec.dependencies deps
  issued : State.Raised (Project.check spec deps (earlier table spec) texts) start reason failure
  located : Returned (Project.locate spec.request texts.keys deps reason.toString) failure msg stop

/-- A package propagated this exact message through its first rejected
    dependency. All its preceding dependency lookups succeeded. -/
structure Transfer (pkgs : Array PackageInput) (id dep msg : String) where
  spec : PackageInput
  table : Table
  at_ : Nat
  member : spec ∈ pkgs
  owner : spec.request.identity = id
  first : Blocker table spec at_ dep msg
  received : table[dep]? = some (.error msg)

inductive Chain (pkgs : Array PackageInput) (msg : String) : String → String → Prop
  | here : Chain pkgs msg key key
  | next (transfer : Transfer pkgs key dep msg) (tail : Chain pkgs msg dep original) : Chain pkgs msg key original

/-- Errors always have an originating package. A present overlay
    identifies the snapshot of the issuing check. The other outcome
    carries the unavailable dependency and its exact absent lookup. -/
inductive Explains (pkgs : Array PackageInput) : Option Overlay → String → String → Prop
  | absent (spec_ : spec ∈ pkgs) (missing : Blocker table spec i dep msg) (none_ : table[dep]? = none)
      (text : msg = absent dep) : Explains pkgs none spec.request.identity msg
  | failed (spec_ : spec ∈ pkgs) (issue : Complaint spec texts msg) : Explains pkgs (some texts) spec.request.identity msg
  | propagated (step : Transfer pkgs key dep msg) (cause : Explains pkgs overlay dep msg) : Explains pkgs overlay key msg

theorem Explains.source {texts} (h : Explains pkgs origin key msg) (provided : origin = some texts) :
    ∃ spec ∈ pkgs, Chain pkgs msg key spec.request.identity ∧ Nonempty (Complaint spec texts msg) := by
  induction h with
  | absent => cases provided
  | failed member issue => cases provided; exact ⟨_,member,.here,⟨issue⟩⟩
  | propagated step _ ih =>
    obtain ⟨spec,mem,route,issue⟩ := ih provided
    exact ⟨spec,mem,.next step route,issue⟩

def Complete (pkgs : Array PackageInput) (table : Table) :=
  ∀ (key msg : String), table[key]? = some (.error msg) → ∃ overlay, Explains pkgs overlay key msg

theorem Review.rejected_at (spec_ : spec ∈ pkgs) (old : Complete pkgs table) (run : Review texts spec table u (.error msg) v) :
    ∃ snapshot, Explains pkgs snapshot spec.request.identity msg := by
  cases run with
  | rejected deps raw locate =>
    exact ⟨some texts,.failed spec_ ⟨table,_,u,_,v,_,gather_ok.mp deps,raw,locate⟩⟩
  | blocked failed =>
    obtain ⟨i,key,b⟩ := gather_error.mp failed
    rcases b.cause with ⟨missing,e⟩ | hit
    · exact ⟨none,.absent spec_ b missing e⟩
    obtain ⟨tab,reason⟩ := old _ _ hit
    exact ⟨tab,.propagated ⟨spec,table,i,spec_,rfl,b,hit⟩ reason⟩

theorem updates : Preserves (Complete pkgs) texts pkgs.toList := by
  intro spec mem images u value v valid inspect key msg lookup
  rw [Std.HashMap.getElem?_insert] at lookup
  split at lookup
  · rename_i same
    rw [←eq_of_beq same]
    cases Option.some.inj lookup
    exact inspect.rejected_at (Array.mem_toList.mp mem) valid
  · exact valid key msg lookup

def Explained (p : Project) := Complete p.packages p.images

theorem Explained.after (init : Explained p) (run : Returned (p.refresh texts changed) u out v) : Explained out := by
  obtain ⟨same,known⟩ := maintains run init updates
  rwa [Explained,same]

end Projects.Refresh

end ViveProofs.Diagnostics.Editor
