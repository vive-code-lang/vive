-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Cost.Postorder.Reader
import ViveProofs.Cost.Worklist

/-! Postorder searches inspect each fresh vertex once and pay once per enqueued child, including duplicate edges and cycles. -/
namespace ViveProofs.Cost.Postorder

open Vive.Analysis.Postorder

open Worklist (weight degree growth)

variable {α : Type} [BEq α] [Hashable α] {next : Lookup α}

structure Limits (next : Lookup α) (live depth : Nat) (w : Work α) : Prop where
  pops : w.pops ≤ live + weight (degree next) w.reads
  emits : w.emits ≤ depth + w.reads.length
  depth : w.depth ≤ depth + w.reads.length
  pending : w.pending ≤ live + weight (growth next) w.reads

theorem Run.limits (r : Run next todo st f a acc c out w) : Limits next (waiting todo st) st.length w := by
  induction r with
  | finish => constructor <;> simp [waiting]
  | emit _ ih | reuse _ _ ih | cycle _ _ _ ih =>
    obtain ⟨pops,emits,depth,parked⟩ := ih
    constructor <;> simp only [waiting,Work.emit,Work.pop,Option.toList,List.nil_append,List.length_cons,List.length_nil,
      List.flatMap_cons,List.length_append] at * <;> omega
  | open_ _ _ read_ _ ih =>
    obtain ⟨pops,emits,depth,parked⟩ := ih
    constructor <;> simp only [waiting,Work.pop,Option.toList,List.singleton_append,List.length_cons,List.flatMap_cons,
      List.length_append,Worklist.weight_cons,growth,degree,read_,Except.toOption,Option.getD_some] at * <;> omega
  | fail _ _ _ => constructor <;> simp [Work.pop,waiting] <;> omega

structure Complete (next : Lookup α) (live depth done : Nat) (out : List α) (w : Work α) : Prop where
  pops : w.pops = live + weight (degree next) w.reads
  emits : w.emits = depth + w.reads.length
  size : out.length = done + w.emits

theorem Run.complete (r : Run next todo st f a acc c out w) (ok : out = .ok (nodes,b)) :
    Complete next (waiting todo st) st.length acc.size nodes w := by
  induction r with
  | finish => cases ok; constructor <;> simp [waiting]
  | emit _ ih | reuse _ _ ih | cycle _ _ _ ih =>
    obtain ⟨pops,emits,size⟩ := ih ok
    constructor <;> simp only [waiting,Work.emit,Work.pop,Option.toList,List.nil_append,List.length_cons,List.length_nil,
      List.flatMap_cons,List.length_append,Array.size_push] at * <;> omega
  | open_ _ _ read_ _ ih =>
    obtain ⟨pops,emits,size⟩ := ih ok
    constructor <;> simp only [waiting,Work.pop,Option.toList,List.singleton_append,List.length_cons,List.flatMap_cons,
      List.length_append,Worklist.weight_cons,degree,read_,Except.toOption,Option.getD_some] at * <;> omega
  | fail _ _ _ => contradiction

private def Novel (f a : Std.HashSet α) (rs : List α) := rs.Nodup ∧ ∀ y ∈ rs, ¬f.contains y ∧ ¬a.contains y

variable [LawfulBEq α]

private theorem Run.novel (r : Run next todo st f a acc c out w) : Novel f a w.reads := by
  induction r with
  | finish => simp [Novel]
  | reuse _ _ ih | cycle _ _ _ ih => exact ih
  | @emit todo st c out w x f a result tail_ ih =>
    refine ⟨ih.1,fun t m=>?_⟩
    have ⟨known,active⟩ := ih.2 t m
    by_cases eq : x = t
    · simp [eq] at known
    simpa [Std.HashSet.contains_insert,Std.HashSet.contains_erase,eq] using And.intro known active
  | @open_ x _ _ _ f _ _ _ w a unseen unused _ _ ih =>
    have free : x ∉ w.reads := by
      intro h
      have := (ih.2 x h).2
      simp at this
    refine ⟨List.nodup_cons.mpr ⟨free,ih.1⟩,List.forall_mem_cons.mpr ⟨⟨unseen,unused⟩,?_⟩⟩
    intro t m
    have ⟨known,active⟩ := ih.2 t m
    have ne : x ≠ t := fun eq=>free (eq.symm ▸ m)
    simpa [Std.HashSet.contains_insert,ne] using And.intro known active
  | fail fresh active _ => exact ⟨by simp [Work.pop],List.forall_mem_cons.mpr ⟨⟨fresh,active⟩,by simp⟩⟩

theorem Run.once (r : Run next todo st f a acc c out w) : w.reads.Nodup := r.novel.1

omit [LawfulBEq α] in
theorem Run.inside (r : Run next todo st f a acc c out w) {P : α → Prop}
    (seed : ∀ t ∈ todo, P t) (older : ∀ frame ∈ st, ∀ t ∈ frame.2, P t)
    (next_ : ∀ t, P t → ∀ xs, next t = .ok xs → ∀ x ∈ xs, P x) : ∀ x ∈ w.reads, P x := by
  induction r with
  | finish => simp
  | emit _ ih => exact ih (older _ List.mem_cons_self) (List.forall_mem_cons.mp older).2
  | reuse _ _ ih | cycle _ _ _ ih => exact ih (List.forall_mem_cons.mp seed).2 older
  | open_ _ _ read_ _ ih =>
    obtain ⟨root,tail_⟩ := List.forall_mem_cons.mp seed
    exact List.forall_mem_cons.mpr ⟨root,ih (next_ _ root _ read_) (List.forall_mem_cons.mpr ⟨tail_,older⟩)⟩
  | fail _ _ _ => simpa [Work.pop] using (List.forall_mem_cons.mp seed).1

end ViveProofs.Cost.Postorder
