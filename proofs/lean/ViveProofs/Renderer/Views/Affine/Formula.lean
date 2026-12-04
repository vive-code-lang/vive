-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Views.Affine.Form

/-! Interpret the index forms in the current C slot frame. The
    recognized expressions use the same operators and promotion
    rules as the parsed scalar worker. -/
namespace ViveProofs.Renderer.Views.Affine
open Vive C.Views C.Views.Affine
open Workers (WordVal)
open C.Views.Mapping.Facts (Formula)
variable {env : C.Views.Affine.Env} {base s : Slots} {i : UInt64} {f : Form}

def Holds (env : C.Views.Affine.Env) (base s : Slots) (i : UInt64) :=
  ∀ j f, env j = some f → readWord s j = some (denotes f base i)

theorem operand {x : C.Views.Mapping.Facts.Input} (h : Holds env base s i) (see : known vars env x = some f) :
    WordVal (lookup vars s) x.term (denotes f base i) := by
  cases x with
  | literal k => cases see; rw [number]; exact Mapping.literal k
  | cell v =>
    obtain ⟨key,found,claim⟩ := Option.bind_eq_some.mp see
    exact Renderer.Views.cell found (h _ _ claim)

private theorem compute {x : Formula} (h : Holds env base s i) (see : C.Views.Affine.formula vars env x = some f) :
    WordVal (lookup vars s) x.term (denotes f base i) := by
  cases x with
  | read n => exact operand h see
  | binary op x y =>
    cases op with
    | lowMask => contradiction
    | full op =>
      obtain ⟨a,left,rest⟩ := Option.bind_eq_some.mp see
      obtain ⟨b,right,result⟩ := Option.bind_eq_some.mp rest
      have l := operand h left
      have r := operand h right
      rw [binary_ok result]
      cases op <;> try contradiction
      case add => exact (eval_binary _ l r).trans (Words.add ..)
      case mul => exact (eval_binary _ l r).trans (Words.mul ..)
      case shr => exact (eval_binary _ l (Words.eval_masked r)).trans (Words.shr ..)
      case shl => exact (eval_binary _ l (Words.eval_masked r)).trans (Words.shl ..)

theorem analyzed (h : Holds env base s i) (see : analyze vars env e = some f) :
    WordVal (lookup vars s) e (denotes f base i) := by
  obtain ⟨form,_,read⟩ := Option.bind_eq_some.mp see
  exact form.property ▸ compute h read

end ViveProofs.Renderer.Views.Affine
