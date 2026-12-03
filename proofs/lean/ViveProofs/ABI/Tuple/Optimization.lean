-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.ABI.Tuple.Direct
import ViveProofs.Renderer.Optimization

/-! A completed Reference call in the original selected graph and
a complete call to its public C function have the same status and
ordered output words. Optimization may change the required fuel. -/
namespace ViveProofs.ABI.Tuple
open Vive.C.Scalar
open Vive.Core Reference Reference.Machine
open Vive.Compiler.Optimization (observed)
open Vive.Compiler.ValueABI (Signature WordFrame entryArgs)
open Vive.Compiler.ValueABI.Rendered (Link Lowered)
open Renderer.Optimization (Completed Observation completed_optimized_iff)

private theorem word_arg (raw : WordFrame d n k) (hit : d.args[i]? = some v) :
    v.ty = .word ∧ v.live = decide (i<n) := by
  obtain ⟨ty,live,_⟩ := raw.2 (v,i) (List.mem_zipIdx_iff_getElem?.mpr hit)
  refine ⟨?_,live⟩
  split at ty
  · assumption
  · contradiction

/-- Every raw word frame meets the optimizer's initial shape and
occupancy assumptions, including malformed nominal inputs. -/
theorem word_inputs (raw : WordFrame d n k) (w : Vive.Compiler.ValueABI.Words) :
    FrameOccupancy.Composition.Inputs records d (entryArgs n (n+k) w) := by
  refine ⟨by simp [entryArgs,raw.1],?_,?_,?_⟩
  · intro i v hit
    have inside := (List.getElem?_eq_some_iff.mp hit).1
    rw [raw.1] at inside
    rw [(word_arg raw hit).2]
    by_cases supply : i < n <;> simp [entryArgs,inside,supply]
  · intro i v hit _ view
    rw [(word_arg raw hit).1] at view
    cases view
  · intro i v hit live
    obtain ⟨ty,role⟩ := word_arg raw hit
    have inside : i < n := by simpa [live] using role.symm
    rw [ty]
    have hit := (Array.getElem?_eq_some_iff.mp (input_at (k := k) w i inside))
    exact ⟨.word (w i), (getElem!_pos (entryArgs n (n+k) w) i hit.1).trans hit.2,.word⟩

def Represents (n k : Nat) (slots : List (Option Value)) (words : List Int) :=
  words.length = k ∧ ∀ i < k, ∃ v : UInt64, slots[n+i]? = some (some (.word v)) ∧
    words[i]? = some (v.toNat : Int)

private theorem represented (h : Complete n k slots) :
    Represents n k ((List.range (n+k)).map fun j => slots[j]!) (values n k slots) := by
  refine ⟨by simp [values],fun i hi => ?_⟩
  have got := h i hi
  have inside := (Array.getElem?_eq_some_iff.mp got).1
  refine ⟨word slots (n+i),?_,?_⟩
  · simp [List.getElem_range, hi,inside] at got ⊢
    rwa [getElem!_pos slots (n+i) inside]
  · simp [values,hi,List.getElem_range]

/-- Public status and fresh words in the observed Reference frame
match the pointed-to objects or returned C struct. -/
def Receipt (style : Bool) (dst : Destinations) (caller : Store) (n k : Nat)
    (result : TupleResult) : Observation → Prop
  | none => False
  | some (false,_) => result = declined style k caller
  | some (true,pub_) => ∃ words, Represents n k pub_ words ∧ Delivered style dst words caller result

private theorem Behavior.receipt (h : Behavior style dst caller n k m source result)
    (done : source = .ok (out,final)) :
    final = m ∧ Receipt style dst caller n k result (observed (n+k) out) := by
  cases h with
  | running no => rw [no] at done; cases done
  | refused h => cases h.symm.trans done; exact ⟨rfl,rfl⟩
  | returned ran filled wrote =>
    cases ran.symm.trans done
    exact ⟨rfl,_,represented filled,wrote⟩

private theorem Behavior.completed (h : Behavior style dst caller n k m source result)
    (r : result = .returned ok fields store) :
    ∃ out, source = .ok (out,m) ∧ Receipt style dst caller n k result (observed (n+k) out) := by
  cases h with
  | running _ => cases r
  | refused h => exact ⟨_,h,rfl⟩
  | returned h ready wrote => exact ⟨_,h,_,represented ready,wrote⟩

variable {sig : Signature env fn} {code : Lowered sig graph root style action}
variable (link : Link code source)

private theorem optimized (w : Vive.Compiler.ValueABI.Words) :
    Completed source link.proc policy (sig.args w) m result final ↔
      Completed code.target.graph code.call.body.image.proc policy (sig.args w) m result final :=
  completed_optimized_iff link.chain (word_inputs link.physical w)

theorem source_to_c (ranges : DestinationsOK code.call.public_.adapter dst)
    (objects : Objects code.call.public_.adapter dst caller)
    (done : Completed source link.proc policy (sig.args w) m result final) :
    final = m ∧ ∃ fuel, Receipt style dst caller sig.inputs.width sig.output.width
      (run code.call w dst caller fuel) result := by
  obtain ⟨fuel,out,ran,seen⟩ := (optimized link w).mp done
  obtain ⟨same,effect⟩ := (direct code.call objects ranges fuel).receipt ran
  rw [code.call.body.frame.1] at seen
  exact ⟨same,fuel,seen ▸ effect⟩

theorem c_to_source (ranges : DestinationsOK code.call.public_.adapter dst)
    (objects : Objects code.call.public_.adapter dst caller)
    (ran : run code.call w dst caller fuel = .returned ok fields store) :
    ∃ result, Completed source link.proc policy (sig.args w) m result m ∧
      Receipt style dst caller sig.inputs.width sig.output.width (.returned ok fields store) result := by
  have r := direct code.call (policy := policy) (m := m) (w := w) objects ranges fuel
  obtain ⟨out,done,h⟩ := r.completed ran
  rw [ran] at h
  exact ⟨_,(optimized link w).mpr ⟨fuel,out,done,by rw [code.call.body.frame.1]⟩,h⟩

end ViveProofs.ABI.Tuple
