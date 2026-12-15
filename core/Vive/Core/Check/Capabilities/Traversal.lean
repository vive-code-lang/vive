-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.Capabilities.Expansion

/-! The worklist reads each grant at an instruction's first visit
    and requires all later arrivals to match. A completed walk justifies
    every entry of the returned table with the actual transfer. -/
namespace Vive.Core.Typing.Authority

/-- Compatibility of the linked protocol grants requires the exact state. -/
theorem grant_equal {a b : Standard.Ctx} : Standard.rules.fits a b ↔ a = b := by
  rcases a with ⟨⟨h,u⟩,s,t⟩
  rcases b with ⟨⟨h',u'⟩,s',t'⟩
  change (((h == h' && u == u') &&
    ((Vive.Frame.rules AtomicLibrary.rules).fits s s' &&
     (Vive.Frame.rules ProtocolLibrary.rules).fits t t')) = true) ↔ _
  cases s <;> cases s' <;> cases t <;> cases t' <;>
    simp [Vive.Frame.rules,AtomicLibrary.rules,ProtocolLibrary.rules]

end Vive.Core.Typing.Authority

namespace Vive.Core.Capabilities

open Analysis.Worklist (Run)
open Typing (Arrives Protocols Authorized)
open Typing.Authority (grant_equal)

def Emitted (p : Checked) (names : Std.HashSet String) (q : CheckedProc) (seen : Table) (x : Claim) (es : List Claim) :=
  seen[x.1]? = some x.2 ∧ es = [] ∨ seen[x.1]? = none ∧ expand p names q x.1 x.2 q.code[x.1]! = .ok es

theorem visit_iff : visit p names q x tail seen = .ok (todo,next) ↔
    ∃ edges, Emitted p names q seen x edges ∧ edges ++ tail = todo ∧ seen.insert x.1 x.2 = next := by
  rcases x with ⟨pc,g⟩
  cases previous : seen[pc]? with
  | none =>
    cases e : expand p names q pc g q.code[pc]! <;>
      simp [visit,Emitted,previous,e,Proc.atInstruction,Except.mapError,bind,Except.bind,pure,Except.pure]
  | some held =>
    by_cases eq : g = held
    · subst held
      simp [visit,Emitted,previous,require,grant_equal,Proc.atInstruction,Except.mapError,bind,Except.bind,pure,Except.pure]
    · simp [visit,Emitted,previous,require,grant_equal,eq,Ne.symm eq,Proc.atInstruction,Except.mapError,bind,Except.bind,throw]

def Partial (prior final : Table) := ∀ (pc : Nat) g, prior[pc]? = some g → final[pc]? = some g

def Reaches (held : Table) (edges : List Claim) := ∀ x ∈ edges, held[x.1]? = some x.2

def Verified (p : Checked) (names : Std.HashSet String) (q : CheckedProc) (out : Table) (pc : Nat) (g : Standard.Ctx) :=
  ∃ edges, expand p names q pc g q.code[pc]! = .ok edges ∧ Reaches out edges

structure Completed (p : Checked) (names : Std.HashSet String) (q : CheckedProc) (seen : Table) (pending : List Claim)
    (out : Table) : Prop where
  saved : Partial seen out
  arrives : Reaches out pending
  read : ∀ (i : Nat) g, out[i]? = some g → seen[i]? = some g ∨ Verified p names q out i g

theorem Emitted.saved (sent : Emitted p names q seen item es) : Partial seen (seen.insert item.1 item.2) := by
  intro i g hit
  by_cases same : item.1 = i
  · subst i
    rcases sent with ⟨old,_⟩ | ⟨empty,_⟩
    · rw [Std.HashMap.getElem?_insert_self,←old,hit]
    · rw [empty] at hit; contradiction
  rw [Std.HashMap.getElem?_insert,if_neg (by simpa using same)]
  exact hit

private theorem prepend (sent : Emitted p names q seen item es)
    (after : Completed p names q (seen.insert item.1 item.2) (es ++ rest) out) :
    Completed p names q seen (item :: rest) out := by
  refine ⟨fun i g h => after.saved i g (sent.saved i g h),?_,?_⟩
  · intro x h
    rcases List.mem_cons.mp h with rfl | mem
    · exact after.saved _ _ (by simp)
    · exact after.arrives _ (List.mem_append_right _ mem)
  intro i g done
  rcases after.read _ _ done with written | verified
  · rw [Std.HashMap.getElem?_insert] at written
    split at written
    · rename_i eq
      have pc : item.1 = i := eq_of_beq eq
      cases Option.some.inj written
      subst i
      rcases sent with ⟨prior,_⟩ | ⟨_,create⟩
      · exact .inl prior
      · exact .inr ⟨es,create,fun v m => after.arrives _ (List.mem_append_left _ m)⟩
    · exact .inl written
  · exact .inr verified

theorem completed (run : Run (visit p names q) pending seen history out) (ok : out = .ok last) :
    Completed p names q seen pending last := by
  induction run with
  | empty =>
    cases Except.ok.inj ok
    exact ⟨fun _ _ h => h,by simp [Reaches],fun _ _ h => .inl h⟩
  | failed _ => contradiction
  | step hit _ ih =>
    obtain ⟨_,sent,rfl,rfl⟩ := visit_iff.mp hit
    exact prepend sent (ih ok)

theorem states_iff : states p names q = .ok held ↔
    (q.decl.nativeLeaf.isSome → !q.decl.capabilities.used) ∧
      ∃ h, Run (visit p names q) (entry q) {} h (.ok held) := by
  unfold states
  rw [←Analysis.Worklist.accepts_iff]
  cases q.decl.nativeLeaf.isSome <;> cases q.decl.capabilities.used <;> simp [bind,Except.bind,throw,pure,Except.pure]

theorem verified (hit : states p names q = .ok held) (known : held[i]? = some g) :
    Verified p names q held i g := by
  obtain ⟨_,_,run⟩ := states_iff.mp hit
  exact ((completed run rfl).read i g known).resolve_left (by simp)

theorem state_pc (hit : states p names q = .ok held) (known : held[i]? = some g) : i < q.code.size :=
  expanded_pc (verified hit known).choose_spec.1

theorem arrives_iff : Arrives q held pc g ↔ pc < q.code.size ∧ held[pc]? = some g := by
  simp [Arrives,Typing.Found,grant_equal]

private theorem supplied (hit : states p names q = .ok held) (known : held[i]? = some g) : Arrives q held i g :=
  arrives_iff.mpr ⟨state_pc hit known,known⟩

theorem states_protocols (hit : states p names q = .ok held) : Protocols p q held names := by
  obtain ⟨foreign,h,run⟩ := states_iff.mp hit
  refine ⟨foreign,?_,?_⟩
  · intro nonempty
    have member : (0,q.decl.capabilities.entry.model) ∈ entry q := by
      simp [entry,Array.isEmpty,Nat.ne_of_gt nonempty]
    exact supplied hit ((completed run rfl).arrives _ member)
  intro pc hi g found
  have bound := List.mem_range.mp hi
  obtain ⟨es,e,hs⟩ := verified hit (Option.mem_def.mp (Option.mem_toList.mp found))
  rw [getElem!_pos q.code pc bound] at e
  exact ⟨_,getElem?_pos ..,expansion_iff.mp ⟨es,e,fun x m => supplied hit (hs _ m)⟩⟩

end Vive.Core.Capabilities
