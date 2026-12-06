-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Protocols.Native.Prefix
import Vive.Core.Native
import ViveProofs.Diagnostics.Debug.Definition

/-! Locate a protected invocation in an emitted host wrapper. The
    witness identifies its selected worker and the result or owner
    path used by the renderer. -/
namespace ViveProofs.Protocols.Native

open Vive.Core
open Diagnostics.Debug.Definition (Includes joined)
open Vive.Core.Native
open Vive.Core.Native.HostABI (Publication)
open Vive.Core.Native.Mask (Region)

theorem required_iff : Mask.required p ↔ ∃ q ∈ p.procs, Mask.concurrent q := by
  simp [Mask.required]

abbrev call (worker args : String) := worker ++ "(" ++ args ++ ")"

inductive Form (worker : String) : String → String → Region → Prop
  | publication (p : Publication) (test : Publication.Status) (args : String) (dispose take : List String) :
      Form worker p.decline (if p.resultType.isSome then "reply" else "ok") (p.region test (call worker args) dispose take)
  | copied (args : String) (fault banked workspace : Bool) (dispose : List String) :
      Form worker "false" "ok" (Vive.Core.Native.HostABI.copiedRegion (call worker args) fault banked workspace dispose)
  | borrowed (args ty yes no : String) (attributes : List String) :
      Form worker ("(" ++ ty ++ "){0}") "reply"
        (Vive.Core.Native.BorrowedABI.region attributes (call worker args) ty yes no)

def Enclosed (worker code : String) :=
  ∃ decline value r, Form worker decline value r ∧ Includes (Mask.render (Mask.parent decline value r)) code

theorem Enclosed.prefix (issued : Enclosed worker code) :
    ∃ decline value r, Form worker decline value r ∧ Includes (Mask.render (Mask.parent decline value r)) code ∧
      ∀ {ops}, ops <+: Mask.parent decline value r → Masked (run host (initial prior pending) ops).visits := by
  obtain ⟨d,v,r,kind,found⟩ := issued
  exact ⟨d,v,r,kind,found,fun pre => masked_prefix (.inl pre)⟩

theorem ordinary_tail (p : Publication) (status : Publication.Status) :
    Enclosed worker (intro_ ++ p.finish status (call worker args) true banked dispose take) := by
  refine ⟨_,_,_,.publication p status args dispose take,?_⟩
  exact ((Includes.refl _).after "\n}").before intro_

/-- A protected handoff runs all four phases with cancellation disabled,
    or none if the host cannot enter the region. -/
theorem transfer_visits (p : Publication) (h : Host) :
    let body := p.region test invocation dispose take
    body.prepare = take ∧ body.retire = dispose ∧
      (run h (initial prior pending) (p.guard test invocation dispose take)).visits =
        if enters h (.parent p.decline) prior pending then stages else [] := by
  refine ⟨rfl,rfl,?_⟩
  rw [Publication.guard,parent_spec]
  unfold enters
  dsimp only
  cases i : (entry h (.parent p.decline) prior pending).interrupted h (.disable (.parent p.decline))
  · cases h.disable <;> cases r : h.restore <;> simp [restored,r,Report.record,visits,Publication.region,finish]
  · simp [finish]

theorem copied_tail :
    Enclosed worker (intro_ ++ Vive.Core.Native.HostABI.copiedFinish (call worker args) true fault banked workspace dispose ++ "\n}") :=
  ⟨_,_,_,.copied args fault banked workspace dispose, ⟨intro_,"\n}",rfl⟩⟩

theorem borrowed_tail (at_ : Vive.Core.Native.BorrowedABI.finish true attr (call worker args) ty yes no ∈ lines) :
    Enclosed worker (String.intercalate "\n" lines) :=
  ⟨_,_,_,.borrowed args ty yes no attr, joined at_ _⟩

end ViveProofs.Protocols.Native
