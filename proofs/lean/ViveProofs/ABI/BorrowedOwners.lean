-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.BorrowedABI
import Vive.Core.IR.Traversal
import Vive.Analysis.Reachable

/-! A Rust binding lends shared word slices to retained worker inputs.
    The certificate concerns operand uses in the selected worker graph.
    Operand semantics, native lowering and the host remain separate obligations. -/
namespace ViveProofs.ABI.BorrowedOwners
open Vive.Core Native.BorrowedABI
open ScalarInputs (Formal)

def operand? : Op → Option Nat
  | .len _ v | .load _ v _ => some v
  | _ => none

/-- Calls forward a borrowed actual only to covered positions. Ordinary
    operations may read its extent and elements but cannot otherwise use it. -/
def Permitted (inputs : List Formal) (i : Nat) : Instr → Prop
  | .step (.call name _ args _) .. => ∀ j, args[j]? = some i → (name,j) ∈ inputs
  | .step op .. => op.implicitFrame = false ∧
      (operand? op = some i ∨
        SlotUse.fold op true (fun ok _ j => ok && i != j) = true)
  | _ => True

private def Covered (inputs : List Formal) (i : Nat) (row : Array OwnerUses) :=
  ∃ xs, row[i]? = some (.ok xs) ∧ xs ⊆ inputs

private theorem calls (name : String) (args : List (Nat × Nat))
    (h : Covered inputs i (args.foldl (fun uses (k,j) => uses.modify k (·.map ((name,j) :: ·))) row)) :
    Covered inputs i row ∧ ∀ j, (i,j) ∈ args → (name,j) ∈ inputs := by
  induction args generalizing row with
  | nil => exact ⟨h,by simp⟩
  | cons x args ih =>
    obtain ⟨k,j⟩ := x
    obtain ⟨⟨xs,hit,sub⟩,rest⟩ := ih h
    rw [Array.getElem?_modify] at hit
    by_cases eq : k = i
    · subst k
      rw [if_pos rfl] at hit
      obtain ⟨u,before,issued⟩ := Option.map_eq_some'.mp hit
      cases u with
      | error _ => contradiction
      | ok ys =>
        cases issued
        simp only [List.mem_cons,Prod.mk.injEq,true_and,or_imp,forall_and,forall_eq]
        exact ⟨⟨ys,before,fun _ mem => sub (.tail _ mem)⟩,sub (.head _),rest⟩
    · exact ⟨⟨xs,by simpa [eq] using hit,sub⟩,by simpa [Ne.symm eq] using rest⟩

private theorem touched (op : Op) (read : Option Nat) (reject : OwnerUses → OwnerUses)
    (error : ∀ u ys, reject u ≠ .ok ys)
    (hit : Covered inputs i (SlotUse.fold op row fun xs _ j =>
      if read == some j then xs else xs.modify j reject)) :
    Covered inputs i row ∧ (read = some i ∨ SlotUse.fold op true (fun ok _ j => ok && i != j) = true) := by
  let rel := fun (xs : Array OwnerUses) (ok : Bool) =>
    Covered inputs i xs → Covered inputs i row ∧ (read = some i ∨ ok = true)
  have slot (j : Nat) (xs) (b) (prior : rel xs b) :
      rel (if read == some j then xs else xs.modify j reject) (b && i != j) := by
    intro ⟨ys,hit,sub⟩
    by_cases eq : j = i
    · subst j
      split at hit
      · exact ⟨(prior ⟨ys,hit,sub⟩).1,.inl (eq_of_beq ‹_›)⟩
      · rw [Array.getElem?_modify,if_pos rfl] at hit
        obtain ⟨_,_,done⟩ := Option.map_eq_some'.mp hit
        exact (error _ _ done).elim
    · have original : xs[i]? = some (.ok ys) := by
        split at hit <;> simpa [Array.getElem?_modify,eq] using hit
      simpa [Ne.symm eq] using prior ⟨ys,original,sub⟩
  revert hit
  apply Operation.foldOperands_rel op rel
  · exact fun h => ⟨h,.inr rfl⟩
  · exact fun _ => slot
  · intro a xs b h
    cases a with
    | lit _ => exact h
    | reg j => exact slot j xs b h

private theorem step (h : Covered inputs i (ownerStep row ins)) :
    Covered inputs i row ∧ Permitted inputs i ins := by
  unfold ownerStep at h
  split at h
  · obtain ⟨prior,all⟩ := calls _ _ h
    exact ⟨prior,fun j hit => all j (List.mk_mem_zipIdx_iff_getElem?.mpr hit)⟩
  · rename_i op y n other
    have error (msg : String) (u : OwnerUses) (ys : List Formal) :
        (u.bind fun _ => .error msg) ≠ .ok ys := by cases u <;> simp [Except.bind]
    dsimp only at h
    split at h
    · obtain ⟨ys,hit,_⟩ := h
      rw [Array.getElem?_map] at hit
      obtain ⟨u,_,bad⟩ := Option.map_eq_some'.mp hit
      exact (error _ u ys bad).elim
    · obtain ⟨row,permits⟩ := touched op _ _ (error _) h
      rw [Permitted.eq_2 _ _ _ _ _ other]
      exact ⟨row,by simp_all,permits⟩
  · rw [Permitted.eq_3] <;> first | assumption | exact ⟨h,trivial⟩

private theorem worker (h : Covered inputs i (ownerUses q)) :
    (∃ s, q.decl.args[i]? = some s ∧ s.ty = .owner ∧ s.live ∧
      q.decl.liveOnExit true s ∧ q.decl.liveOnExit false s) ∧
    ∀ ins ∈ q.code.toList, Permitted inputs i ins := by
  have inspect (code : List Instr) (row : Array OwnerUses)
      (h : Covered inputs i (code.foldl ownerStep row)) :
      Covered inputs i row ∧ ∀ ins ∈ code, Permitted inputs i ins := by
    induction code generalizing row with
    | nil => exact ⟨h,by simp⟩
    | cons ins rest ih =>
      obtain ⟨prior,all⟩ := ih _ h
      obtain ⟨covered,first⟩ := step prior
      exact ⟨covered,by simpa using ⟨first,all⟩⟩
  unfold ownerUses at h
  rw [←Array.foldl_toList] at h
  obtain ⟨⟨ys,hit,_⟩,all⟩ := inspect _ _ h
  refine ⟨?_,all⟩
  simp only [Proc.withExitMasks,Proc.withExitMask,Vive.Analysis.withMembers,Array.getElem?_map] at hit
  obtain ⟨s,pos,issued⟩ := Option.map_eq_some'.mp hit
  change (if s.ty == .owner && s.live && q.decl.liveOnExit true s && q.decl.liveOnExit false s then _ else _) = _ at issued
  split at issued
  · rename_i retained
    refine ⟨s,by simpa using pos,?_⟩
    simpa only [Bool.and_eq_true,beq_iff_eq,and_assoc] using retained
  · contradiction

private theorem render_owners (built : render m q symbol req protect = .ok w)
    (owner : q.decl.args.any (·.ty == .owner)) :
    checkOwnerBorrows m.graph q.decl = .ok () := by
  unfold render at built
  obtain ⟨_,issued,_⟩ := Result.bind_ok built
  unfold checkedOutputs at issued
  by_cases foreign : (!m.layout.allocators.isEmpty || m.graph.procs.any (·.decl.needsHost)) = true
  · rw [if_pos foreign] at issued
    contradiction
  rw [if_neg foreign] at issued
  iterate 3 obtain ⟨_,_,issued⟩ := Result.bind_ok issued
  rw [if_pos owner] at issued
  obtain ⟨_,read,_⟩ := Result.bind_ok issued
  exact read

open Vive.Analysis.Reachable

/-- Admission covers every Rust word-owner input and every formal reached
    by its forwarding calls, including cycles. -/
theorem retained_reads (built : render m entry symbol req protect = .ok w)
    (owner : entry.decl.args.any (·.ty == .owner)) :
    ∃ inputs : List Formal,
      (∀ i s, entry.decl.args[i]? = some s → s.ty = .owner → (entry.decl.name,i) ∈ inputs) ∧
      ∀ name i, (name,i) ∈ inputs → ∃ q, m.graph.findProc? name = some q ∧
        (∃ s, q.decl.args[i]? = some s ∧ s.ty = .owner ∧ s.live ∧
          q.decl.liveOnExit true s ∧ q.decl.liveOnExit false s) ∧
        ∀ ins ∈ q.code.toList, Permitted inputs i ins := by
  have issued := render_owners built owner
  unfold checkOwnerBorrows at issued
  obtain ⟨found,read,_⟩ := Result.bind_ok issued
  obtain ⟨closed,seed⟩ := extendFromRoots_closed (by simp [Closed]) read
  refine ⟨found.toList,?_,?_⟩
  · intro i s hit ty
    exact seed (List.mem_filterMap.mpr ⟨(s,i),List.mk_mem_zipIdx_iff_getElem?.mpr hit,by simp [ty]⟩)
  · intro name i member
    obtain ⟨xs,hit,sub⟩ := closed _ member
    simp only [Checked.indexByName_eq] at hit
    cases proc : m.graph.findProc? name with
    | none => rw [proc] at hit; contradiction
    | some q =>
      refine ⟨q,rfl,worker ⟨xs,?_,sub⟩⟩
      rw [proc] at hit
      change ((ownerUses q)[i]?).getD _ = .ok xs at hit
      cases role : (ownerUses q)[i]? <;> rw [role] at hit
      · contradiction
      · exact congrArg some hit

end ViveProofs.ABI.BorrowedOwners
