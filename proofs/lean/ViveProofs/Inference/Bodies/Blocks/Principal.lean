-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Bodies.Blocks.Sequence
import ViveProofs.Inference.Bodies.Principal

/-! A block solves its incoming call contracts jointly with all
    local names. Its model gives a principal result for each
    position, including newly introduced locals. -/
namespace ViveProofs.Inference.Bodies.Blocks
open Vive.Surface Vive.Surface.Elaboration Unification

theorem Tracks.generated {value : α} {pass : Solve α} (track : Tracks q ctx rule pass) (ok : pass q = .ok value z) :
    ∃ cs, Generated (output α) q ctx rule (value,z) z cs .block := by
  unfold Tracks at track
  rw [observe_ok ok] at track
  exact track

abbrev derivations (q : Problem) (xs : Array Stmt) := Solution q (block (config q) xs.toList)

def Solved (q z : Problem) (checks : Checks) (stop : Bool) (w : World) (out : Bool × World) (ds : List Demand) :=
  ∃ free, let σ := z.store.forest.resolve free
    world q σ = w ∧ (stop,world z σ) = out ∧ demands σ checks = ds

theorem principal (forms : Forms allowed q.env xs) (ctx : Entry allowed q) (run : statements xs top q = .ok exit z) :
    ∃ cs, z.constraints.toList = q.constraints.toList ++ cs ∧
      ∀ w out ds, derivations q xs w out ds ↔ Solved q z cs exit w out ds := by
  obtain ⟨cs,h⟩ := (generates forms ctx).generated run
  exact ⟨cs,h.state.checks,fun _ _ _ => solutions h ctx.context.captures⟩

theorem consistent (forms : Forms allowed q.env xs) (ctx : Entry allowed q) :
    (∃ exit z, statements xs top q = .ok exit z) ↔ ∃ w out ds, derivations q xs w out ds := by
  have h := possible (generates (top := top) forms ctx).forget
  rw [h]
  constructor
  · rintro ⟨w,stop,ds,seen,next,term⟩; exact ⟨w,(stop,next),ds,seen,term⟩
  · rintro ⟨w,⟨stop,next⟩,ds,seen,term⟩; exact ⟨w,stop,ds,seen,next,term⟩

theorem parameters (forms : Forms allowed q.env xs) (ctx : Entry allowed q)
    (run : statements xs top q = .ok exit z) : SignatureAnswers q (block (config q) xs.toList) z := by
  obtain ⟨_,h⟩ := (generates forms ctx).generated run
  exact signature_answers h ctx.context.captures

def bound (q : Problem) (xs : Array Stmt) (name : String) (t : Ty) :=
  ∀ w out ds, derivations q xs w out ds → out.2.locals name = some t

def admits (q : Problem) (xs : Array Stmt) (name : String) (t : Ty) :=
  ∃ w out ds, derivations q xs w out ds ∧ out.2.locals name = some t

theorem locals {n : String} (forms : Forms allowed q.env xs) (ctx : Entry allowed q)
    (run : statements xs top q = .ok exit z) (seen : z.locals[n]? = some l) (read : l.observation = false) :
    (∀ ty, (z.store.typeOf l.var).1 = some ty ↔ bound q xs n ty) ∧
      ((z.store.typeOf l.var).1 = none ↔ ∀ ty, admits q xs n ty) := by
  obtain ⟨_,h⟩ := (generates forms ctx).generated run
  let query := fun (_ : World) (out : Bool × World) => out.2.locals n
  have input (σ : Assignment) : query (world q σ) ((output Bool).value (exit,z) σ) = some (σ l.var) := by
    change named z σ n = _
    simp [named,seen,read]
  exact ⟨fun _ => fixes (project := query) h ctx.context.captures input,
    flexible (project := query) h ctx.context.captures input⟩

end ViveProofs.Inference.Bodies.Blocks
