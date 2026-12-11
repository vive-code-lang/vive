-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Provider.Invocation
import Vive.Core.Reference.Library.Execution

/-! A worker's public input and output share the same prefix width.
    Projecting the returned frame to that width suffices to resume
    the actual caller on either ordinary exit or a fault. -/
namespace Vive.Compiler.Correspondence.PublicInvocation
open Core Reference

def publicStop (size : Nat) : Machine.Stop → Machine.Stop
  | .fault f => .fault f
  | .returned tag slots => .returned tag (slots.toList.take size).toArray

theorem published (h : Library.Prefix pub slots) : publicStop pub.size (.returned ok slots) = .returned ok pub := by
  unfold Library.Prefix at h
  simp [publicStop,h]


def Runs (p : Checked) (q : CheckedProc) (policy : RunPolicy) (vals : Slots) (m : Memory)
    (oracle : Provider.Oracle σ) (host : σ) (reply : Machine.Stop) (mem : Memory) (final : σ) :=
  ∃ result, Provider.Execution p policy oracle (Machine.frame q vals) [] m host result mem final ∧ publicStop vals.size result = reply

private theorem get (args : Slots) (inside : i < n) : (args.toList.take n).toArray[i]! = args[i]! := by
  simp only [Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,List.getElem?_toArray,List.getElem?_take,inside,
    ↓reduceIte,Array.getElem?_toList]

private theorem restore (s vals : Slots) (args : List Nat) (n : Nat) (bound : args.length ≤ n) :
    restoreArgs s args (vals.toList.take n).toArray = restoreArgs s args vals := by
  have assign (s : Slots) (ps : List (Nat×Nat)) (ok : ∀ p ∈ ps, p.2 < n) :
      ps.foldl (fun t (i,j) => t.set! i (vals.toList.take n).toArray[j]!) s =
        ps.foldl (fun t (i,j) => t.set! i vals[j]!) s := by
    induction ps generalizing s with
    | nil => rfl
    | cons p ps ih =>
      obtain ⟨i,j⟩ := p
      obtain ⟨head,tail_⟩ := List.forall_mem_cons.mp ok
      simp only [List.foldl_cons]
      rw [get vals head]
      exact ih _ tail_
  apply assign
  intro p mem
  exact Nat.lt_of_lt_of_le (List.getElem?_eq_some_iff.mp (List.mem_zipIdx_iff_getElem?.mp mem)).1 bound

private theorem projected {f : Machine.Frame} {args : List Nat} (bound : args.length ≤ n) (reply : Machine.Stop) :
    Provider.Continues p policy oracle (f.save args [] yes no) ks (publicStop n reply) m h out final k =
      Provider.Continues p policy oracle (f.save args [] yes no) ks reply m h out final k := by
  cases reply with
  | fault => rfl
  | returned =>
    simp only [publicStop,Provider.Continues,Machine.Frame.save,Machine.Continuation.resume,restoreParents,List.foldl_nil]
    rw [restore _ _ _ _ bound]

variable {f : Machine.Frame} {oracle : Provider.Oracle σ}


theorem invoke {guarantee : Machine.Stop → Memory → σ → Prop}
    (spec : ∀ out mem final, Runs p q policy vals m oracle host out mem final ↔ guarantee out mem final)
    (site : f.proc.code[f.pc]? = some (.step (.call name ts args []) yes no))
    (prep : prepareCall f.slots args [] = .ok (some (vals,[])))
    (found : p.findProc? name = some q) (ordinary : q.decl.nativeLeaf = none) :
    Provider.Execution p policy oracle f stack m host result mem final ↔
      ∃ reply mid observed, guarantee reply mid observed ∧
        Provider.Continues p policy oracle (f.save args [] yes no) stack reply mid observed result mem final := by
  have local_ : Machine.findProc p name = .ok q := by rw [Machine.findProc,found]
  have covered := Nat.le_of_eq (prepare_size prep).symm
  rw [Provider.Execution.invoked site prep local_]
  simp only [Provider.Invocation,ordinary,←spec]
  constructor
  · rintro ⟨reply,mid,obs,run,next⟩
    refine ⟨_,mid,obs,⟨_,run,rfl⟩,?_⟩
    rw [projected covered]; exact next
  · rintro ⟨_,mid,obs,⟨reply,run,rfl⟩,next⟩
    rw [projected covered] at next
    exact ⟨reply,mid,obs,run,next⟩

end Vive.Compiler.Correspondence.PublicInvocation
