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
      (trampoline e.frames.channel (call (e.toModule.symbol s.right.name) args))) ++ "\n}" := by
  unfold Emitter.joinTrampoline at built
  obtain ⟨_,_,built⟩ := Result.bind_ok built
  cases built
  exact ⟨_,_,rfl⟩

theorem copied_issued
    (built : HostABI.copiedBuffer layout d symbol target true fault ieee embedded value workspace frames = .ok w) :
    Enclosed target w.code := by
  unfold HostABI.copiedBuffer at built
  cases value <;> simp only [Bool.false_eq_true,if_false,if_true,pure_bind] at built
  · obtain ⟨_,_,built⟩ := Result.bind_ok built
    split at built <;> try contradiction
    split at built <;> try contradiction
    repeat' obtain ⟨_,_,built⟩ := Result.bind_ok built
    cases built
    exact copied_tail
  · simp [throw,bind,Except.bind] at built

theorem host_issued
    (built : HostABI.exportWrapper m q symbol true embedded value workspace checks = .ok w) :
    Enclosed (m.symbol q.decl.name) w.code := by
  unfold HostABI.exportWrapper at built
  repeat' obtain ⟨_,_,built⟩ := Result.bind_ok built
  by_cases owner : q.decl.args.head?.any (fun s => s.live && s.ty == .owner)
  · simp only [owner,if_true] at built
    by_cases blocked : workspace && (m.faulty.contains q.decl.name || !OwnerHeaders.fixed q 0)
    · simp only [blocked,if_true,throw,bind,Except.bind] at built
      cases built
    · simp only [blocked,if_false,pure_bind,bind_pure] at built
      exact copied_issued built
  · simp only [owner,if_false] at built
    cases workspace
    · cases state : HostABI.stateSlot? q.decl <;>
        simp only [state,Option.isNone_none,Option.isNone_some,Bool.false_eq_true,if_false,if_true,pure_bind] at built
      all_goals
        repeat' first
          | obtain ⟨_,_,built⟩ := Result.bind_ok built
          | (cases Except.ok.inj built; exact ordinary_tail _ _)
          | (change Except.error _ = .ok w at built; cases built)
          | split at built
    · change Except.error _ = .ok w at built
      cases built

end ViveProofs.Protocols.Native
