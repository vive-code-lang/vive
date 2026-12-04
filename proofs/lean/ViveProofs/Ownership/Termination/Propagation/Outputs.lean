-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Ownership.Termination.Propagation.Records

/-!
# Word outputs and vacated positions

A successful scalar assignment publishes a word even
when its value depends on unknown inputs. Dropping a
resource and ending loans leave their slots vacant.
-/
namespace ViveProofs.Ownership.Termination.Propagation
open Vive.Core Reference

def outputs : Reader
  | s,.set dst _ => some (certain s _ true (s.set! dst .wordAny) (by
      intro _ _ _ _ fit raw
      obtain ⟨_,_,out⟩ := Result.bind_ok raw
      cases Except.ok.inj out
      exact ⟨rfl,fit.set .wordAny _⟩))
  | s,.bin _ dst _ _ => some (certain s _ true (s.set! dst .wordAny) (by
      intro _ _ _ _ fit raw
      obtain ⟨_,_,more⟩ := Result.bind_ok raw
      obtain ⟨_,_,out⟩ := Result.bind_ok more
      cases Except.ok.inj out
      exact ⟨rfl,fit.set .wordAny _⟩))
  | s,.drop i => some (certain s _ true (s.set! i .vacant) (by
      intro _ _ _ _ fit raw
      obtain ⟨_,_,out⟩ := Result.bind_ok raw
      cases Except.ok.inj out
      exact ⟨rfl,fit.set .vacant _⟩))
  | s,.clear i => some (certain s _ true (s.set! i .vacant) (by
      intro _ _ _ _ fit raw
      cases Except.ok.inj raw
      exact ⟨rfl,fit.set .vacant _⟩))
  | s,.endLoans ids => some (certain s _ true (vacate s ids) (by
      intro _ _ _ _ fit raw
      cases Except.ok.inj raw
      exact ⟨rfl,fit.vacate _⟩))
  | _,_ => none

end ViveProofs.Ownership.Termination.Propagation
