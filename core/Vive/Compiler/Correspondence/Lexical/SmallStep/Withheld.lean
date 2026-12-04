-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.SmallStep.Interruption
import Vive.Compiler.Correspondence.Lexical.SmallStep.Blocking

/-! The only unanswered request of a verified lexical invocation
    is a prepared external call whose oracle has no reply. This
    also covers dynamically supplied task-launch decisions. -/
namespace Vive.Compiler.Correspondence.Lexical
namespace SmallStep
def Blocks (p : Borrowed.Program ch) (key : String) (args : Borrowed.Actuals) (w : ch.carrier) :=
  Stalls (dispatch p) (start p key args) w

theorem divergence_iff {ch : Borrowed.Channel} {p : Borrowed.Program ch} {w : ch.carrier} (det : Exclusive ch) :
    Diverges p key args w ↔ ¬Converges p key args w ∧ ¬Blocks p key args w := by
  have eq : Diverges p key args w ↔ (¬∃ value z, Returns p key args w value z) ∧ ¬Blocks p key args w :=
    Endless.iff (fixed det)
  simpa only [returns_iff,Converges] using eq

namespace Requested
open Core Core.Reference
open Region.Reference (World Local activation actual)
variable {σ : Type} {oracle : Provider.Oracle σ} {b : Borrowed.Family enabled arbiter}

def missing (oracle : Provider.Oracle σ) : Watcher σ :=
  fun key args w => ¬∃ effect z, oracle key args w.1 w.2 effect z

private theorem locate {w : World σ} (ok : b.Closed) (host : b.admits oracle) (allowed : permission b site req args)
    (fail : Disabled (dispatch (b.model oracle)) site req args w) : intercept arbiter (missing oracle) req args w := by
  apply Classical.byContradiction
  intro silent
  apply fail
  refine canAsk (oracle := oracle) ok allowed ?_ ?_
  · intro key f yes eq offered sz
    cases eq
    obtain ⟨effect,z,ran⟩ := Classical.byContradiction silent
    have valid := (Launch.supplies.rest host) yes offered sz ran
    exact ⟨some (f.packet effect),(effect.mem,z),sz,effect,ran,valid,rfl,rfl⟩
  · intro g n eq
    cases eq
    cases arbiter with
    | none => exact ⟨_,w,rfl,rfl⟩
    | some key =>
      have no : ¬missing oracle (.external key) #[] w := fun bad => silent ⟨_,rfl,bad⟩
      obtain ⟨effect,z,ran⟩ := Classical.byContradiction no
      exact ⟨_,(effect.mem,z),effect,ran,rfl,rfl⟩

private theorem withheld {w : World σ} (h : intercept arbiter (missing oracle) req args w) :
    Disabled (dispatch (b.model oracle)) site req args w := by
  cases req <;> try contradiction
  case launch =>
    obtain ⟨key,rfl,missing_⟩ := h
    rintro ⟨_,z,_,⟨out,ran,_,_⟩,_⟩
    exact missing_ ⟨out,z.2,ran⟩
  case foreign =>
    rintro ⟨_,z,_,⟨_,_,ret,call,_⟩,_⟩
    exact h ⟨ret,z.2,call⟩

private theorem member {policy : RunPolicy} (ok : b.Closed) (m : Borrowed.Member b key plan) (host : b.admits oracle)
    (grant : b.program.agrees policy b.denials) (fits : m.profile.accepts xs) (args : Borrowed.aligned m.proc xs) :
    Blocks (b.model oracle) key xs world ↔ Intent.seeks (b.model oracle) (intercept arbiter (missing oracle)) key xs world := by
  constructor
  · rintro ⟨_,_,path,no⟩
    have safe := prefix_safe ok m host grant fits args path
    refine ⟨_,_,path,?_⟩
    exact Safe.unavailable (send := dispatch (b.model oracle)) (fun allows disabled => locate ok host allows disabled) safe no
  · rintro ⟨_,_,path,hit⟩
    exact ⟨_,_,path,Current.unavailable (send := dispatch (b.model oracle)) (fun v => withheld v) hit⟩

theorem blocks_iff (c : Borrowed.Certificate p g name target denials enabled nominal format arbiter) (input : Inputs c xs)
    (host : Launch.supplies g arbiter (enabled → HostFrame.conforms g oracle)) :
    Blocks ((p.serial policy denials).on (.host enabled oracle arbiter)) name xs (mem,h) ↔
      Pending g policy oracle (missing oracle) c.entry.proc (Borrowed.callArgs xs (resultWidth c.entry.proc)) mem h :=
  (member (c.closed.serial policy) (c.entry.serial policy) host rfl input.fits input.1).trans (prefix_iff c input host)

private theorem local_ {b : Borrowed.Family false} (allowed : permission b site req args)
    (seen : intercept none watch req args w) : False := by
  cases req <;> try simp [intercept] at seen
  cases allowed with
  | call picked _ _ => cases picked
  | foreign picked _ => cases picked

theorem closed (c : Borrowed.Certificate p g name target denials false nominal format) (input : Inputs c xs) :
    ¬Pending g policy oracle watch c.entry.proc (Borrowed.callArgs xs (resultWidth c.entry.proc)) mem h := by
  let ok := c.closed.serial policy
  let m := c.entry.serial policy
  have host : Launch.supplies g none (false → HostFrame.conforms g oracle) := by simp [Launch.supplies]
  intro seen
  obtain ⟨_,_,path,hit⟩ := (prefix_iff c input host).mpr seen
  have safe := prefix_safe ok m host rfl input.fits input.1 path
  obtain ⟨_,_,_,yes,notice⟩ := safe.admitted hit
  exact local_ yes notice

end Requested

end SmallStep

end Vive.Compiler.Correspondence.Lexical
