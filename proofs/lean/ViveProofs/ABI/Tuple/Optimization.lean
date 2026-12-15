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
open Vive.Compiler.ValueABI (WordFrame entryArgs)
open Vive.Compiler.ValueABI.Rendered (Body Link Lowered Origin Schema)
open Renderer.Optimization (Completed Observation completed_certificate)

theorem framed_inputs (size : d.args.length = n+k)
    (frame : ∀ (i : Nat) (v : Slot), d.args[i]? = some v →
      v.live = decide (i<n) ∧ (v.live → v.ty.isByteView = false ∧ FrameOccupancy.Composition.layout records v.ty = .word))
    (w : Vive.Compiler.ValueABI.Words) :
    FrameOccupancy.Composition.Inputs records d (entryArgs n (n+k) w) := by
  refine ⟨by simp [entryArgs,size],?_,?_,?_⟩
  · intro i v hit
    have inside := (List.getElem?_eq_some_iff.mp hit).1
    rw [size] at inside
    rw [(frame i v hit).1]
    by_cases supply : i < n <;> simp [entryArgs,inside,supply]
  · intro i v hit live view
    rw [((frame i v hit).2 live).1] at view
    cases view
  · intro i v hit live
    obtain ⟨role,ty⟩ := frame i v hit
    have inside : i < n := by simpa [live] using role.symm
    rw [(ty live).2]
    have hit := Array.getElem?_eq_some_iff.mp (input_at (k := k) w i inside)
    exact ⟨.word (w i), (getElem!_pos (entryArgs n (n+k) w) i hit.1).trans hit.2,.word⟩

/-- Every raw word frame meets the optimizer's initial shape and
occupancy assumptions, including malformed nominal inputs. -/
theorem word_inputs (raw : WordFrame d n k vacantOnRefusal) (w : Vive.Compiler.ValueABI.Words) :
    FrameOccupancy.Composition.Inputs records d (entryArgs n (n+k) w) := by
  refine framed_inputs raw.1 ?_ w
  intro i v hit
  obtain ⟨ty,live,_⟩ := raw.2 (v,i) (List.mem_zipIdx_iff_getElem?.mpr hit)
  refine ⟨live,fun _ => ?_⟩
  split at ty
  · rw [show v.ty = .word by assumption]; exact ⟨rfl,rfl⟩
  · contradiction

def Represents (n k : Nat) (slots : List (Option Value)) (words : List Int) :=
  words.length = k ∧ ∀ i < k, ∃ v : UInt64, slots[n+i]? = some (some (.word v)) ∧
    words[i]? = some (v.toNat : Int)

theorem represented (h : Complete n k slots) :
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

theorem Behavior.receipt (h : Behavior style dst caller n k m source result)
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

variable (path : Origin source target root n k)

private theorem origin_iff (selected : target.findProc? root = some proc) (w : Vive.Compiler.ValueABI.Words) :
    Completed source path.proc policy (entryArgs n (n+k) w) m result final ↔
      Completed target proc policy (entryArgs n (n+k) w) m result final := by
  obtain ⟨original,left,physical,same⟩ := path
  cases same with
  | direct => cases Option.some.inj (selected.symm.trans left); rfl
  | optimized c => exact completed_certificate c left selected (word_inputs physical w)

variable (body : Body a n k target root unit mode) {code : Nat → TupleResult}

theorem delayed_receipt (all : ∀ fuel, ∃ i, fuel ≤ i ∧ i ≤ fuel*mode.width ∧ Behavior style dst caller n k m
    (exec target policy i (frame body.image.proc (entryArgs n (n+k) w)) [] m) (code fuel))
    (done : Completed source path.proc policy (entryArgs n (n+k) w) m result final) :
    final = m ∧ ∃ fuel, Receipt style dst caller n k (code fuel) result := by
  obtain ⟨fuel,out,ran,seen⟩ := (origin_iff path body.image.selected w).mp done
  obtain ⟨_,lo,_,ok⟩ := all fuel
  obtain ⟨same,effect⟩ := ok.receipt (Library.more ran lo)
  rw [body.frame.1] at seen
  exact ⟨same,fuel,seen ▸ effect⟩

theorem reference_receipt (body : Body a n k target root unit)
    (all : ∀ fuel, Behavior style dst caller n k m
      (exec target policy fuel (frame body.image.proc (entryArgs n (n+k) w)) [] m) (code fuel))
    (done : Completed source path.proc policy (entryArgs n (n+k) w) m result final) :
    final = m ∧ ∃ fuel, Receipt style dst caller n k (code fuel) result :=
  delayed_receipt path body (fun fuel => ⟨fuel, Nat.le_refl _, by simp [Vive.Compiler.Rendered.Groups.Mode.width], all fuel⟩) done

theorem receipt_reference (executes : Behavior style dst caller n k m
    (exec target policy fuel (frame body.image.proc (entryArgs n (n+k) w)) [] m) actual)
    (ran : actual = .returned ok fields store) :
    ∃ result, Completed source path.proc policy (entryArgs n (n+k) w) m result m ∧
      Receipt style dst caller n k (.returned ok fields store) result := by
  obtain ⟨out,done,h⟩ := executes.completed ran
  rw [ran] at h
  exact ⟨_,(origin_iff path body.image.selected w).mpr ⟨fuel,out,done,by rw [body.frame.1]⟩,h⟩

variable {sig : Schema} {c : Lowered sig graph root style action mode}
variable (link : Link c source)

theorem source_to_c (ranges : DestinationsOK c.call.public_.adapter dst)
    (objects : Objects c.call.public_.adapter dst caller)
    (done : Completed source link.proc policy (sig.args w) m result final) :
    final = m ∧ ∃ fuel, Receipt style dst caller sig.arity sig.width
      (run c.call w dst caller fuel) result :=
  delayed_receipt link c.call.body (direct_within c.call objects ranges) done

theorem c_to_source (ranges : DestinationsOK c.call.public_.adapter dst)
    (objects : Objects c.call.public_.adapter dst caller)
    (ran : run c.call w dst caller fuel = .returned ok fields store) :
    ∃ result, Completed source link.proc policy (sig.args w) m result m ∧
      Receipt style dst caller sig.arity sig.width (.returned ok fields store) result := by
  obtain ⟨_,_,_,ok⟩ := direct_within (m := m) (policy := policy) (w := w) c.call objects ranges fuel
  exact receipt_reference link c.call.body ok ran

end ViveProofs.ABI.Tuple
