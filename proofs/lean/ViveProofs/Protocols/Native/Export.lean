-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Protocols.Native.Emission

/-! Recover the masked plan from the actual native lowering result.
    A caller plan targets the selected entry. A joined child targets
    the right worker of the admitted fork. -/
namespace ViveProofs.Protocols.Native

open Vive.Core
open Vive.Core.Native

theorem child_issued {e : Emitter} (built : e.joinTrampoline s = .ok code) :
    ∃ intro_ args, code = intro_ ++ Mask.render (Mask.child
      (trampoline e.frames.channel (e.forkCall s true "frame->pair" args))) ++ "\n}" := by
  unfold Emitter.joinTrampoline at built
  obtain ⟨_,_,built⟩ := Result.bind_ok built
  cases built
  exact ⟨_,_,rfl⟩

theorem copied_issued
    (built : HostABI.copiedBuffer layout d symbol target options fault ieee frames = .ok w)
    (masked : options.protectCancellation = true) : Enclosed target w.code := by
  unfold HostABI.copiedBuffer at built
  cases mode : options.byValue <;> simp only [mode,masked,Bool.false_eq_true,if_false,if_true,pure_bind] at built
  · obtain ⟨_,_,built⟩ := Result.bind_ok built
    split at built <;> try contradiction
    split at built <;> try contradiction
    repeat' obtain ⟨_,_,built⟩ := Result.bind_ok built
    cases built
    exact copied_tail
  · simp [throw,bind,Except.bind] at built

open Diagnostics.Debug.Definition (Includes)

/-- A split entry forwards its checked frame to this symbol’s executor. -/
def ProtectedRoute (symbol worker code : String) (split : Bool) : Prop :=
  Enclosed worker code ∨ split ∧ ∃ b : HostABI.BoundFrame, b.symbol = symbol ∧ Includes b.forward code

theorem host_route
    (built : HostABI.exportWrapper m q symbol
      {protectCancellation := true, embedded, byValue := value, workspace, invalidInputs := checks,
       form, reborrow, sharedFrame, storageDeclared, cleanupFP} = .ok w) :
    ProtectedRoute symbol (m.symbol q.decl.name) w.code
      (if form.prepared then form == .bound .dispatch else sharedFrame) := by
  unfold HostABI.exportWrapper at built
  repeat' obtain ⟨_,_,built⟩ := Result.bind_ok built
  by_cases owner : q.decl.args.head?.any (fun s => s.live && s.ty == .owner)
  · simp only [owner,if_true] at built
    by_cases blocked : workspace && (m.faulty.contains q.decl.name || !OwnerHeaders.fixed q 0)
    · simp only [blocked,if_true,throw,bind,Except.bind] at built
      cases built
    · simp only [blocked,if_false,pure_bind,bind_pure] at built
      exact .inl (copied_issued built rfl)
  · simp only [owner,if_false] at built
    cases workspace
    · simp only [Bool.false_eq_true,if_false,pure_bind] at built
      repeat' obtain ⟨_,_,built⟩ := Result.bind_ok built
      cases ready : form.prepared
      · cases sharedFrame <;> simp only [ready,Bool.false_eq_true,↓reduceIte] at built ⊢ <;> cases built
        · exact .inl (ordinary_tail (banked := m.frames.banked q.decl.name) _ _)
        · exact .inr ⟨rfl,_,rfl,(Includes.refl _).before _⟩
      · cases dispatch : form == .bound .dispatch <;>
          simp only [ready,dispatch,Bool.false_eq_true,↓reduceIte] at built ⊢ <;> cases built
        · exact .inl (ordinary_tail (banked := m.frames.banked q.decl.name) _ _)
        · exact .inr ⟨rfl,_,rfl,(Includes.refl _).before _⟩
    · change Except.error _ = .ok w at built
      cases built

theorem host_issued
    (built : HostABI.exportWrapper m q symbol
      {protectCancellation := true, embedded, byValue := value, workspace,
       invalidInputs := checks, form, reborrow, storageDeclared} = .ok w)
    (direct : (form == .bound .dispatch) = false := by rfl) :
    Enclosed (m.symbol q.decl.name) w.code := by
  rcases host_route built with guarded|⟨split,_⟩
  · exact guarded
  · simp [direct] at split

end ViveProofs.Protocols.Native
