-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Service.Body.Parser.Pthreads.Source

/-!
# Origins of all pthread sites in parsed definitions

Read each non-direct fork from the same parent function, label
and trampoline in one selected C source. The source remains
available for inspecting the exact create and join operands.
-/
namespace Vive.C.Service.Body.Parser.Pthreads

def clause (texts : List String) (f : Function) (b : String × Block) :=
  match b.2.last with
  | .fork site => site.mode == LaunchMode.direct || texts.any (fun src => located src f b.1 site)
  | _ => true

def verify (texts : List String) (defs : Definitions) :=
  defs.all (fun f => f.proc.blocks.all (clause texts f))

def Listed (defs : Definitions) (f : Function) (label : String) (site : Fork) :=
  f ∈ defs ∧ (label,Block.mk [] (.fork site)) ∈ f.proc.blocks

instance : Decidable (Listed defs f lbl site) := by unfold Listed; infer_instance

theorem verified {label : String} (ok : verify texts defs) (mem : Listed defs f label site) (pthread : site.mode ≠ .direct) :
    Describes texts f label site := by
  have h := List.all_eq_true.mp (List.all_eq_true.mp ok _ mem.1) _ mem.2
  simp only [clause,Bool.or_eq_true,beq_iff_eq] at h
  exact appears (h.resolve_left pthread)

end Vive.C.Service.Body.Parser.Pthreads
