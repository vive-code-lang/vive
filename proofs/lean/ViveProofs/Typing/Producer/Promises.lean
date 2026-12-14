-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Preservation
import ViveProofs.Typing.Producer.Suffix

/-! A preservation claim observes writes to a named formal on every
    path. Claims transfer across an allocation when the corresponding
    write footprints agree. Calls identify the same actual slots. -/
namespace ViveProofs.Typing.Allocation
open Vive.Core

private theorem map_eq (h : Allocates src dst) (f : Instr → α) (same : ∀ (r : ReadMap) ins, f (r.instruction ins) = f ins) :
    src.map f = dst.map f := by
  apply Array.ext_getElem?
  intro i
  obtain ⟨r,hit⟩ := h i
  simp only [Array.getElem?_map,hit]
  cases src[i]? <;> simp [same]

private def note (ins : Instr) (s : Std.HashSet Nat) := CallFrame.track s ins

private def arguments (wanted : Nat → Bool) (ins : Instr) : List CallFrame.Formal :=
  match ins with
  | .step (.call name _ args _) .. => args.zipIdx.filterMap fun (a,j) => if wanted a then some (name,j) else none
  | _ => []

private theorem noted (r : ReadMap) (ins : Instr) : note (r.instruction ins) = note ins := by
  cases ins <;> try rfl
  rename_i op _ _
  cases op <;> try rfl
  case destination o | object o | host o | protocol o | bank o | sinit _ o => cases o <;> rfl

private theorem arguments_eq (r : ReadMap) (ins : Instr) : arguments want (r.instruction ins) = arguments want ins := by
  cases ins <;> try rfl
  rename_i op _ _
  cases op <;> try rfl
  case destination o | object o | host o | protocol o | bank o => cases o <;> rfl
  case call => simp only [ReadMap.instruction,map_call,arguments]

theorem Allocates.forwards (h : Allocates src dst) : CallFrame.forwards src f = CallFrame.forwards dst f := by
  have same := map_eq h (arguments f) arguments_eq
  change (src.toList.map (arguments f)).flatten = (dst.toList.map (arguments f)).flatten
  simpa using congrArg (fun xs => xs.toList.flatten) same

theorem Allocates.tracked (h : Allocates src dst) : CallFrame.tracked src = CallFrame.tracked dst := by
  have e := map_eq h note noted
  simpa only [CallFrame.tracked,Array.foldl_map,note] using congrArg (fun xs => xs.foldl (fun s g => g s) {}) e

theorem Allocates.demands (h : Allocates src dst) : CallFrame.demands src = CallFrame.demands dst := by
  simp only [CallFrame.demands,h.tracked,h.forwards]

end ViveProofs.Typing.Allocation

namespace ViveProofs.Typing.Producer
open Vive.Core

def Sparse (d : Proc) := d.slots.any (fun slot => slot.ty matches .slots _)

def Preserving (q : CheckedProc) := ∀ pc ∈ List.range q.code.size,
  (match q.code[pc]! with
    | .step op .. => !primitive op || stable op || SSA.original q.graph pc
    | _ => true) = true

instance : Decidable (Preserving q) := by unfold Preserving; infer_instance

def Portable (p : Checked) (plan : CallFrame.Plan) := CallFrame.validates p plan ∧
  ∀ key ∈ plan.toList, ∀ q ∈ (p.findProc? key.1).toList, Preserving q

instance : Decidable (Portable p plan) := by unfold Portable; infer_instance

private theorem basic_keeps (r : ReadMap) (h : (!primitive (r.operation op) || stable (r.operation op))) :
    CallFrame.keeps plan i ok op = CallFrame.keeps plan i ok (r.operation op) := by
  rcases Bool.or_eq_true_iff.mp h with call | old
  · rw [primitive_eq] at call
    unfold primitive at call
    split at call <;> try contradiction
    rw [Allocation.map_call]
    simp [CallFrame.keeps,Function.comp_def]
  exact keeps_eq r op (by rwa [stable_eq] at old)

theorem Preserving.keeps {pc : Nat} (valid : Preserving q) (enc : SSA.Encodes q.graph raw) (r : ReadMap)
    (input : raw[pc]? = some (.step op y n)) (target : q.code[pc]? = some (.step (r.operation op) y n)) :
    CallFrame.keeps plan i side op = CallFrame.keeps plan i side (r.operation op) := by
  obtain ⟨hi,site⟩ := Array.getElem?_eq_some_iff.mp target
  have ok := valid pc (List.mem_range.mpr hi)
  rw [getElem!_pos q.code pc hi,site] at ok
  rcases Bool.or_eq_true_iff.mp ok with basic | original
  · exact basic_keeps r basic
  have actual := enc.step original input
  have eq := IR.Instruction.step.inj (Option.some.inj (target.symm.trans actual))
  rw [eq.1]

theorem refusal_eq (r : ReadMap) (op : Op) : CallFrame.canRefuse (r.operation op) = CallFrame.canRefuse op := by
  have both := Allocation.canTakeFailure_eq r op
  cases op <;> try exact both
  case protocol a => cases a <;> rfl
  case destination a | object a | host a | bank a => cases a <;> exact both

theorem Preserving.edges (valid : Preserving q) (enc : SSA.Encodes q.graph raw) (map_ : Allocation.Allocates raw q.code) :
    CallFrame.edges raw plan i = CallFrame.edges q.code plan i := by
  funext point
  obtain ⟨pc,b⟩ := point
  obtain ⟨r,hit⟩ := map_ pc
  cases input : raw[pc]? <;> simp only [input,Option.map_none,Option.map_some] at hit
  · simp [CallFrame.edges,CallFrame.advance,input,hit]
  rename_i ins
  cases ins <;> simp only [CallFrame.edges,CallFrame.advance,CallFrame.outcomes,CallFrame.carries,input,hit,Option.map,ReadMap.instruction]
  rw [refusal_eq,Allocation.canTakeFailure_eq,valid.keeps enc r input hit,valid.keeps enc r input hit]

theorem Preserving.checks (valid : Preserving q) (enc : SSA.Encodes q.graph raw) (map_ : Allocation.Allocates raw q.code)
    (before : src key.1 = some raw) (after : dst key.1 = some q.code) :
    CallFrame.checks src plan key = CallFrame.checks dst plan key := by
  have same : CallFrame.intact raw key.2.2 = CallFrame.intact q.code key.2.2 := by
    funext pt
    obtain ⟨r,hit⟩ := map_ pt.1
    unfold CallFrame.intact
    rw [hit]
    cases raw[pt.1]? <;> try rfl
    rename_i ins; cases ins <;> rfl
  exact CallFrame.checks_congr before after (valid.edges enc map_) same

abbrev Supply := CallFrame.Claim → Bool

def noClaims : Supply := fun _ => false

def Supply.Includes (p q : Supply) := ∀ k, p k → q k

theorem Supply.Includes.empty : Supply.Includes noClaims q := fun _ h => Bool.noConfusion h

def supported (p : Checked) (q : CheckedProc) (plan : CallFrame.Plan) : Supply := fun k =>
  plan.contains k && Sparse q.decl && (CallFrame.demands q.code).contains (CallFrame.formal k) && decide (Portable p plan)

theorem supported_iff : supported p q plan k ↔
    Sparse q.decl ∧ Portable p plan ∧ CallFrame.formal k ∈ CallFrame.demands q.code ∧ plan.contains k := by
  simp only [supported,Bool.and_eq_true,decide_eq_true_eq,List.contains_iff_mem]
  constructor
  · exact fun ⟨⟨⟨a,b⟩,c⟩,d⟩ => ⟨b,d,c,a⟩
  exact fun ⟨b,d,c,a⟩ => ⟨⟨⟨a,b⟩,c⟩,d⟩

theorem supported_plan : Supply.Includes (supported p q plan) plan.contains :=
  fun _ h => (supported_iff.mp h).2.2.2

theorem supported_empty (p : Checked) (q : CheckedProc) : supported p q {} = noClaims := by
  funext k
  simp [supported,noClaims]

end ViveProofs.Typing.Producer
