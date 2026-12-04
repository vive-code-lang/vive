-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Bodies.Checking.Infer
import ViveProofs.Inference.Bodies.Checking.Scalar

/-! After a successful shared check, the final type at each
    signature position satisfies the header policy that held
    when the solver entered that procedure. -/
namespace ViveProofs.Inference.Bodies.Checking
open Vive.Surface Vive.Surface.Elaboration Unification

def Policies (env : TypeEnv) (work : Array Work) (answer : Setup.Answer) :=
  ∀ w ∈ work, ∃ t, Persistence.ReadyWith env answer w t

def Contracts (s : Headers.Schema) (work : Array Work) := Policies s.env work (Declarations.Required s work)

theorem has_policy (header : Group.Header q w sig t) : Persistence.ReadyWith q.env (Setup.Known q) w t := by
  have eq : Persistence.signature q w = sig := by
    simp [Persistence.signature,Std.HashMap.get!_eq_getElem!,Std.HashMap.getElem!_eq_getD_default,
      Std.HashMap.getD_eq_getD_getElem?,header.lookup]
  have len : sig.params.size = w.function.params.size := by
    simpa [Group.labels,Group.names] using congrArg List.length header.names
  apply (Persistence.available_with (fun _ _ => Iff.rfl) rfl header.lookup len).mp
  unfold Persistence.Available
  rw [eq]
  exact (Persistence.checkContract_iff ..).mpr header.entry

theorem HeadersAt.policies {work : Array Work} (hs : HeadersAt q work.toList) : Policies q.env work (Setup.Known q) :=
  fun w mem => let ⟨_,t,e⟩ := hs w (Array.mem_toList.mpr mem); ⟨t,has_policy e⟩

theorem HeadersAt.names {work : Array Work} (hs : HeadersAt q work.toList) : Output.Named work q :=
  fun w mem => let ⟨sig,_,h⟩ := hs w (Array.mem_toList.mpr mem); ⟨sig,h.lookup,h.names⟩

theorem Contracts.proposed (decls : Declarations.Program s work) (scalar : Scalars s.env)
    (compatible : Declarations.Compatible s work) (policy : Contracts s work) : Policies s.env work (Declarations.Proposal s work) :=
  fun w mem => let ⟨t,h⟩ := policy w mem; ⟨t,eligible mem (decls _ mem) scalar compatible h⟩

end ViveProofs.Inference.Bodies.Checking
