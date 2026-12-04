-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Views.Foreign.Resume
import ViveProofs.Renderer.Hosted.Dispatch

/-! A call and its reply match under the explicit empty-view and
    write contracts. Failed window preflights need no provider. -/
namespace ViveProofs.Renderer.Views.Foreign
open Vive Core Core.Reference Native.ViewC.Foreign
open Core.Native.ScalarC.Hosted (Writes ports produce)
open C.Views.Foreign (Input Output canonical)
open Group (Current Stack Related)
variable {p : Checked} {root symbol : String} {u : C.TranslationUnit} {reg : Catalog}
variable {rule : Native.ViewC.Group.ExternalRule p u.definitions} {im : Native.ViewC.Group.Image p root symbol u .entire rule}
variable {notes : Core.Typing.Notes} {policy : RunPolicy} {scope : Interleaving.Addresses}
  {m before : Memory} {f : Native.ViewC.Group.Member p u.definitions} {start s : Slots}
  {pc : Nat} {c : C.Views.Slots} {loc : String} {ks : List Machine.Continuation} {ls : List C.Views.Program.Saved}
variable (typed : Core.Typing.WellTyped p root notes)
variable (cur : Current im notes policy scope m f start pc s c loc)
  (stack : Stack im notes policy scope m f start ks ls) (bounds : Interleaving.Confined scope before m)

variable {q : CheckedProc} {xs : List Nat} {ws : List CallWindow} {y z : Nat}
  (b : Binding reg u.declarations f loc q xs ws y z)
  (site : f.proc.code[pc]? = some (.step (.call q.decl.name [] xs ws) y z))
  {parents : List (Nat × ByteView)} (opened : prepareCall s xs ws = .ok (some (passed b s,parents)))

open Hosted (Matched pure_match)
open C.Views.Foreign (effect)

include typed cur stack bounds b site in
theorem matchCall (sup : Supplies reg host) :
    Matched (Src p policy reg host ⟨f.proc,pc,s⟩ ks m st)
      (C.Scalar.Foreign.Step host (effect u.definitions f.worker ⟨loc,c,m.regions⟩ ls) st)
      (Related im notes policy scope before) := by
  have wins := Group.windows typed cur.typed site
  rcases Group.preflight b.plan cur.storage wins with ⟨reject,fail⟩ | ⟨allow,checks,ps,open_⟩
  · obtain ⟨_,_,ran,entered,rel⟩ := Group.refusal typed b.plan site b.found cur stack bounds reject fail
    refine pure_match ran ?_ rel
    simp [effect,C.Views.Foreign.pending,b.found,b.unresolved,reject,guard,C.Views.Program.advance,C.Views.Program.ordinary,entered]
    rfl
  · have init := inputs typed cur b site open_
    obtain ⟨values,gather,store,access_⟩ := Group.gather b.plan cur.pins init wins checks cur.storage
    let h := b.adapter.handler
    let arg := h.inputs (C.Views.inherit values) m.regions
    have request_ := requested (ls := ls) b allow gather (ready b.adapter init store.inherit)
    have exact_ : canonical arg = request (profile q.decl) (passed b s) m := captured b.adapter init store.inherit
    have give {r final} : host h.body.symbol arg st r final ↔ host h.body.symbol (request (profile q.decl) (passed b s) m) st r final := by
      rw [←exact_]
      exact sup.empty _ _ _ _ _
    have next {r final} (given : host h.body.symbol (request (profile q.decl) (passed b s) m) st r final) :
        Related im notes policy scope before (.next (answered b s ps r) ks (edited m r)) (continuation b values c ls r) := by
      obtain ⟨writes,edit⟩ := sup.writes b.adapter.registered given
      exact resume typed cur stack bounds b site open_ store access_ writes edit
    constructor
    · intro out final src
      obtain ⟨r,called,rfl⟩ := (step_iff b site open_).mp src
      exact ⟨_,.query request_ (give.mpr called),next called⟩
    · intro out final obs
      rw [request_] at obs
      cases obs with
      | pure bad => cases bad
      | query req called =>
        cases C.Scalar.Foreign.BlockEffect.query.inj req
        exact ⟨_,(step_iff b site open_).mpr ⟨_,give.mp called,rfl⟩,next (give.mp called)⟩

end ViveProofs.Renderer.Views.Foreign
