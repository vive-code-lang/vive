-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.ABI.Aggregates.Frames
import ViveProofs.ABI.Mapped.Bodies.Stack
import ViveProofs.Renderer.Hosted.Dispatch

/-! A provider call is a single step at the caller. The request
carries the same arguments in both machines. The status determines
which outputs become live when the private frame resumes. -/
namespace ViveProofs.ABI.Aggregates.Providers
open Vive.Core Native Native.MappedC Native.MappedC.Bodies Native.MappedC.Bodies.Providers Reference Reference.Machine
open ScalarC.Hosted (Adapter Catalog ports produce Writes Supplies)
open Vive.C.Mapped
open Body (Cells Space Invocation)
open Body.Providers (program)
open Vive.C.Scalar.Foreign (Host Reply)
open ViveProofs.ABI.Mapped.Bodies (Holds Stack Related Position Path passed restored positioned matched_internal)
open Renderer.Hosted (Src Matched requestedArgs answered)
variable {registry : Catalog} {p : Checked} {w : Context} {pc : Nat} {xs : List Nat} {site : Invocation}
variable {m : Memory} {space : Space} {cells : Cells} {s : Slots} {r : Reply} {ds : Option (List String)}
variable {u : Vive.C.TranslationUnit} {g : Image registry p name sym u ds}

private def resume (a : Adapter reg p texts target site.symbol) (w : Context) (cells : Cells)
    (stack : List Body.Saved) (r : Reply) :=
  Body.Providers.resume w.worker site cells stack r.ok (a.handler.finish (Body.Providers.storage (site.passed cells)) r)

private theorem offer {a : Adapter registry p u.definitions target site.symbol}
    (h : Ready (code := program u) ds w pc xs site yes no a)
    (held : Holds (unitInventory p u).schema space m (w.row pc) cells s)
    (read : w.worker.fetch (Vive.C.label pc) = some (.call site)) :
    Body.Providers.effect (program u) space w.worker ⟨Vive.C.label pc,cells⟩ stack =
      .query ⟨a.handler.symbol,requestedArgs a s xs,resume a w cells stack⟩ := by
  obtain ⟨missing,types,_,link⟩ := h
  have ext := Option.isNone_iff_eq_none.mp missing
  have fit : site.params (Body.Providers.parameters a.handler) := link.1.1
  obtain ⟨ready,_,live⟩ := passed link.1 held
  have capture := Renderer.Hosted.captured a.shape (incoming a.direct live)
  have resolved : (program u).adapters.get (·.name) site.symbol = some a.handler :=
    ((program u).adapters.first (·.name) site.symbol).trans a.resolved
  have types_ : ∀ v ∈ a.handler.params, v.ty = .u64 := by simpa using types
  simp [Body.Providers.effect,Body.step,read,Body.enter,ext,Body.Providers.offer,resolved,types,fit,ready,
    Vive.C.Scalar.Foreign.Handler.request,capture,guard,requestedArgs,resume,if_pos types_]
  rfl

private theorem response {a : Adapter registry p u.definitions target site.symbol}
    (h : Ready (code := program u) ds w pc xs site yes no a) (writes : Writes (ports a.proc.decl) r)
    (hit : w.proc.code[pc]? = some (.step (.call target [] xs []) yes no))
    (read : w.worker.fetch (Vive.C.label pc) = some (.call site))
    (valid : Valid (unitInventory p u) g.keys w (Bound registry p (program u) ds))
    (size : s.size = w.proc.decl.slots.length) (path : Path w policy pc s)
    (held : Holds (unitInventory p u).schema space m (w.row pc) cells s) (parents : Stack g space m policy w cells ks cs) :
    Related g space m policy (.next (answered a w.proc yes no s xs r) ks m) (resume a w cells cs r) := by
  have link := h.2.2.2
  obtain ⟨_,_,live⟩ := passed link.1 held
  obtain ⟨finish,results_⟩ := Renderer.Hosted.publication a.shape (incoming a.direct live) writes
  let values := produce (ports a.proc.decl) (gatherArgs s xs) r
  have route : restores w (receiver a) (w.row pc) xs site r.ok (if r.ok then yes else no) := by
    exact (link.2 r.ok).resolve_right (fun absent => absent rfl)
  simp only [resume,finish,Body.Providers.resume,answered,route.1]
  exact .running valid ((SlotTransfer.restored_size ..).trans size) (path.next (.call hit r.ok values))
    (restored size route held (retained a _ r) (outgoing a.direct (by simp) results_))
    (parents.update (Body.untouched read _ _))

private theorem defined (h : Related g space m policy src_ target) : target ≠ .undefined := by
  cases h <;> intro bad <;> cases bad

private theorem pure_effect (h : Body.step space (unitInventory p u).unit w.worker cur stack ≠ .undefined) :
    Body.Providers.effect (program u) space w.worker cur stack =
      .pure (Body.step space (unitInventory p u).unit w.worker cur stack) := by
  change Body.step space (program u).workers w.worker cur stack ≠ .undefined at h
  change _ = Vive.C.Scalar.Foreign.BlockEffect.pure (Body.step space (program u).workers w.worker cur stack)
  unfold Body.Providers.effect
  cases step_ : Body.step space (program u).workers w.worker cur stack
  case undefined => exact (h step_).elim
  all_goals rfl

theorem transitions {service : Host σ} (sup : Supplies registry service)
    (valid : Valid (unitInventory p u) g.keys w (Bound registry p (program u) ds))
    (size : s.size = w.proc.decl.slots.length) (path : Path w policy pc s)
    (point : Position (unitInventory p u).schema space m policy w pc cells s) (parents : Stack g space m policy w cells ks cs) :
    Matched (Src p policy registry service ⟨w.proc,pc,s⟩ ks m st)
      (Vive.C.Scalar.Foreign.Step service (Body.Providers.effect (program u) space w.worker ⟨Vive.C.label pc,cells⟩ cs) st)
      (Related g space m policy) := by
  rcases (positioned valid size path point parents).symm with ⟨_,run_,rel⟩ | ⟨pcOK,held⟩
  · exact Renderer.Hosted.ordinary_match run_ (pure_effect (defined rel)) rel
  obtain ⟨i,b,logical,physical,pair_|hook⟩ := valid.sites pc pcOK
  · obtain ⟨_,run_,rel⟩ := matched_internal valid logical physical pair_ size path held parents
    exact Renderer.Hosted.ordinary_match run_ (pure_effect (defined rel)) rel
  · cases hook with
    | adapter a h =>
      exact Renderer.Hosted.query_match a sup logical (offer h held physical)
        (fun _ writes => response h writes logical physical valid size path held parents)

end ViveProofs.ABI.Aggregates.Providers
