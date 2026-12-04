-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Views.Providers.Restore

/-! The complete call reads the matched adapter, passes the same
    words to its service and resumes with the checked staged store.
    Every defined ordinary step uses the ordinary dispatcher. -/
namespace ViveProofs.Renderer.Views.Providers
open Vive Core Core.Reference Native.ViewC.Providers
open Core.Native.ScalarC.Hosted (ports Port Writes produce)
open SlotTransfer (actuals)
open FrameOccupancy.Composition (Inputs)
open C.Views.Provider (cells loaded)
open C.Views.Call (Route)
variable {p : Checked} {ds texts : List String} {f : Native.ViewC.Group.Member p texts}
  {s : Slots} {c : C.Views.Slots} {m : Memory} {i j : Nat} {r : Route}
variable (b : Binding reg ds f loc q xs y n)

open C.Views.Program (Next Saved)
open C.Views.Provider (effect pending)
open C.Scalar.Foreign (Reply)

abbrev continuation (c : C.Views.Slots) (heap : C.Views.Heap) (ks : List Saved) (reply : Reply) :=
  C.Views.Provider.finish b.site f.worker ⟨loc,c,heap⟩ ks b.routes reply.ok
    (b.adapter.handler.finish (cells c b.routes) reply)

theorem requested (st : Storage f.worker.vars.length m s c) (ins : Frame b s) :
    effect texts f.worker ⟨loc,c,m.regions⟩ ks =
      .query ⟨b.adapter.handler.symbol,Hosted.requestedArgs b.adapter s xs,continuation b c m.regions ks⟩ := by
  have ready := supplied b st ins
  have capture := Hosted.captured b.adapter.shape (incoming b st ins)
  simp [guard,effect,b.pending,C.Views.Provider.enter,b.adapter.resolved,b.placed,ready,C.Scalar.Foreign.Handler.request,
    capture,Hosted.requestedArgs]

theorem responded (st : Storage f.worker.vars.length m s c) (ins : Frame b s) (writes : Writes (profile b) reply) :
    ∃ store, Posted b s reply store ∧ continuation b c m.regions ks reply =
      .go f.worker ⟨b.site.toInvocation.exit reply.ok,updated b c store,m.regions⟩ ks := by
  obtain ⟨done,out⟩ := Hosted.publication b.adapter.shape (incoming b st ins) writes
  exact ⟨_,out,by rw [continuation,done]; rfl⟩

private theorem missing {w : C.Views.Worker} {x : C.Views.Frame} (asked : pending texts w x.label = some site) :
    C.Views.Program.advance (C.Views.Program.resolve texts) w x ks = .undefined := by
  unfold pending at asked
  obtain ⟨block,found,read⟩ := Option.bind_eq_some.mp asked
  cases block <;> try contradiction
  rename_i place
  have cond : place.preflight.isNone && (C.Views.Program.resolve texts place.symbol).isNone := by
    obtain ⟨_,test_,_⟩ := Option.bind_eq_some.mp read
    by_cases h : place.preflight.isNone && (C.Views.Program.resolve texts place.symbol).isNone
    · exact h
    · simp [guard,h] at test_
  have ⟨pre,none_⟩ := Bool.and_eq_true_iff.mp cond
  have no := Option.isNone_iff_eq_none.mp none_
  have ok := Option.isNone_iff_eq_none.mp pre
  simp [C.Views.Program.advance,C.Views.Program.ordinary,found,C.Views.Program.enter,C.Views.Call.Site.rejected,ok,no]

theorem ordinary {w : C.Views.Worker} {x : C.Views.Frame}
    (valid : C.Views.Program.advance (C.Views.Program.resolve texts) w x ks ≠ .undefined) :
    effect texts w x ks = .pure (C.Views.Program.advance (C.Views.Program.resolve texts) w x ks) := by
  unfold effect
  cases h : pending texts w x.label with
  | none => rfl
  | some site => exact (valid (missing h)).elim

end ViveProofs.Renderer.Views.Providers
