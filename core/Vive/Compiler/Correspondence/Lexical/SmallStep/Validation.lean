-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.SmallStep.Projection

/-! Every reachable command of a certified source program can return
    or take another transition under a responsive supplier. The
    ordinary lexical evaluator exhausts every budget precisely on
    inputs that admit an infinite sequence of source transitions. -/
namespace Vive.Compiler.Correspondence.Lexical
namespace SmallStep
open Core Reference
open Borrowed (aligned)
variable {enabled nominal : Bool}

def Inputs (c : Borrowed.Certificate p g name target denials enabled nominal format arbiter) (xs : Borrowed.Actuals) :=
  aligned c.entry.proc xs ∧ (nominal → c.entry.defn.decl.accepts xs)

theorem Inputs.fits {c : Borrowed.Certificate p g name target denials enabled nominal format arbiter} (h : Inputs c xs) :
    c.entry.profile.accepts xs := by
  cases nominal
  · exact Borrowed.allowed
  · exact Borrowed.Declaration.accepts_iff.mpr (h.2 rfl)

theorem controlled_ready (c : Borrowed.Certificate p g name target denials enabled nominal format arbiter)
    (h : Inputs c xs) (host : Launch.supplies g arbiter (enabled → HostFrame.conforms g oracle))
    (native : enabled → Responsive g oracle) (choose : Launch.Responsive oracle arbiter) :
    Ready ((p.serial policy denials).on (.host enabled oracle arbiter)) name xs world :=
  controlled_member choose (c.closed.serial policy) (c.entry.serial policy) host native rfl h.fits h.1

theorem hosted_ready (c : Borrowed.Certificate p g name target denials enabled nominal format)
    (h : Inputs c xs) (host : enabled → HostFrame.conforms g oracle) (native : enabled → Responsive g oracle) :
    Ready ((p.serial policy denials).on (.host enabled oracle)) name xs world :=
  member_ready (c.closed.serial policy) (c.entry.serial policy) host native rfl h.fits h.1

variable (c : Borrowed.Certificate p g name target denials false nominal format)

theorem ready (h : Inputs c xs) : Ready (p.serial policy denials) name xs mem :=
  Ready.local_ (hosted_ready c h (by simp) (by simp))

theorem infinite_iff (h : Inputs c xs) :
    Diverges (p.serial policy denials) name xs mem ↔ Exhausted (p.serial policy denials) name xs mem :=
  (Ready.exhausted_iff (ready c h)).symm

end SmallStep

end Vive.Compiler.Correspondence.Lexical
