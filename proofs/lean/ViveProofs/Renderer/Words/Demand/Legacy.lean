-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.WordDemandBounds

/-! The private recurrence selector induces a word-demand mask
    whose narrow slots are exactly the selected local words. -/
namespace ViveProofs.Renderer.Words.Demand
open Vive.Core

open WordDemand

namespace Legacy

private theorem is_local (h : i ∈ LowWord.select p) :
    p.decl.args.length ≤ i ∧ (p.decl.locals[i-p.decl.args.length]?).any (·.ty == .word) := by
  unfold LowWord.select at h
  split at h
  · have local_ := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (List.mem_filter.mp h).2).1).1
    exact ⟨of_decide_eq_true (Bool.and_eq_true_iff.mp local_).1,(Bool.and_eq_true_iff.mp local_).2⟩
  · contradiction

private def wide (p : CheckedProc) := Array.ofFn fun i : Fin (p.decl.args.length + p.decl.locals.length) =>
  !(LowWord.select p).contains i.val

def mask (p : CheckedProc) := localMask p (wide p)

private theorem atWide (p : CheckedProc) (i : Nat) (size : i < p.decl.args.length + p.decl.locals.length) :
    narrow (wide p) i = !(LowWord.select p).contains i := by
  simp [wide,narrow,size]

theorem chosen (p : CheckedProc) (i : Nat) : narrow (mask p) i = (LowWord.select p).contains i := by
  have only := @is_local p i
  unfold mask localMask
  by_cases formal : i < p.decl.args.length
  · have no : i ∉ LowWord.select p := by intro hi; have := (only hi).1; omega
    simp [narrow,Array.getElem?_append_left,formal,no]
  · have valid : (Array.replicate p.decl.args.length false).size ≤ i := by simp; omega
    have offset : p.decl.args.length + (i-p.decl.args.length) = i := by omega
    unfold narrow
    rw [Array.getElem?_append_right valid]
    simp only [Array.size_replicate,Array.getElem?_mapIdx,List.getElem?_toArray,offset]
    cases slot : p.decl.locals[i-p.decl.args.length]? with
    | none =>
      have no : i ∉ LowWord.select p := by intro hi; simpa [slot] using (only hi).2
      simp [no]
    | some v =>
      have size := (List.getElem?_eq_some_iff.mp slot).1
      change (v.ty == .word && !narrow (wide p) i) = _
      rw [atWide p i (by omega)]
      by_cases picked : i ∈ LowWord.select p
      · have ty_ : v.ty == .word := by simpa [slot] using (only picked).2
        simp [ty_]
      · simp [picked]

private theorem supported (ok : LowWord.permits i op) : (reads op).isSome := by
  cases op <;> simp only [LowWord.permits,Bool.false_eq_true] at ok
  all_goals try rfl
  simp only [reads]
  repeat' first | rfl | split

private theorem mentions (found : reads (.bin f d x y) = some uses) (used : ((.reg i : Arg),req) ∈ uses) :
    (LowWord.masked f x y || LowWord.signedLow f) = false ∧ (LowWord.names i x || LowWord.names i y) := by
  simp only [reads] at found
  split at found
  · cases Option.some.inj found; simp at used
  rename_i take
  refine ⟨by simpa using take,?_⟩
  split at found
  all_goals try split at found
  all_goals cases Option.some.inj found
  all_goals simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at used
  all_goals first
    | rcases used with ⟨rfl,_⟩ | ⟨rfl,_⟩ <;> simp [LowWord.names]
    | obtain ⟨rfl,_⟩ := used; simp [LowWord.names]

private theorem result_only (ok : LowWord.permits i op) (found : reads op = some uses)
    (used : ((.reg i : Arg),req) ∈ uses) : req = .result i := by
  cases op <;> simp only [LowWord.permits,Bool.false_eq_true] at ok
  case bin f d x y =>
    obtain ⟨off,names⟩ := mentions found used
    obtain ⟨mask_,signed⟩ := Bool.or_eq_false_iff.mp off
    simp [mask_,signed,names] at ok
    simp [reads,mask_,signed,ok.2] at found
    subst uses
    simp [ok.1] at used
    exact used.elim And.right And.right
  all_goals cases Option.some.inj found
  all_goals simp at used
  case set =>
    obtain ⟨rfl,rfl⟩ := used
    simp [LowWord.names] at ok
    rw [ok]
  case cmp =>
    rcases used with ⟨rfl,_⟩ | ⟨rfl,_⟩ <;> simp [LowWord.names] at ok
  case byteLoad =>
    obtain ⟨rfl,_⟩ := used
    simp [LowWord.names] at ok

private theorem allowed (hit : p.code[pc]? = some (.step op yes no)) (found : reads op = some uses)
    (u : Arg × Need) (use_ : u ∈ uses) (bounds : StoredWord.Plan p) :
    permitted (mask p) bounds pc u := by
  obtain ⟨arg,req⟩ := u
  cases arg with
  | lit => rfl
  | reg i =>
    cases valid : narrow (mask p) i
    · simp [permitted,valid]
    have mem := List.contains_iff_mem.mp ((chosen p i).symm.trans valid)
    rw [result_only (LowWord.selected_at mem hit) found use_]
    simp [permitted,valid]

/-- Nonempty selection yields a full certificate for every Core
    instruction under the general word-demand transfer rules. -/
def certificate (bounds : StoredWord.Plan p) (nonempty : LowWord.select p ≠ []) : Certificate p bounds where
  mask := mask p
  privateLocals := ⟨wide p,rfl⟩
  checked := by
    apply List.all_eq_true.mpr
    intro pc mem
    have good := List.mem_range.mp mem
    rw [getElem!_pos p.code pc good]
    cases ins : p.code[pc] with
    | ret | jump | fault => rfl
    | step op yes no =>
      have hit : p.code[pc]? = some (.step op yes no) := by simp [good,ins]
      have use_ := LowWord.selected_at (List.head_mem nonempty) hit
      obtain ⟨uses,shape⟩ := Option.isSome_iff_exists.mp (supported use_)
      rw [valid,shape]
      exact List.all_eq_true.mpr (fun u here => allowed hit shape u here bounds)

end Legacy

end ViveProofs.Renderer.Words.Demand
