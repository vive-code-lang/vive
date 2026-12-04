-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.Flow.MaskProof
import Vive.Core.Check.Flow.Places
import Vive.Core.Typing.Frame
import Vive.Core.Result.Lists

/-! Recover the exact source access and transfer checks at the last
    visit to each instruction, with loan lookups expressed as scans. -/
namespace Vive.Core.Check.Flow

open Typing (operands restoresOctets)

def inspectedRole (r : IR.Role) := r matches .read | .update | .address | .actual

private def inputs (op : Op) := op.foldOperands [] (fun xs role i => match role with
  | .read | .update | .address | .actual => i :: xs
  | _ => xs) (fun xs _ => xs)

private theorem input (op : Op) : ∀ pair ∈ (operands op).1, inspectedRole pair.1 → pair.2 ∈ inputs op := by
  apply Operation.foldOperands_rel op
    (fun (ps : List (IR.Role × Nat) × List Nat) (xs : List Nat) => ∀ pair ∈ ps.1, inspectedRole pair.1 → pair.2 ∈ xs)
  · simp
  · intro r i ps xs all pair mem yes
    rcases List.mem_cons.mp mem with rfl | mem
    · cases r <;> first | exact List.mem_cons_self | contradiction
    have old := all pair mem yes
    cases r <;> first | exact old | exact List.mem_cons_of_mem _ old
  · intro word ps xs all
    cases word <;> exact all

private theorem checked_inputs (ok : access c pc s loans op = .ok ())
    (ordinary : restoresOctets op = false) :
    ∀ i ∈ inputs op, loans.mutableRoots.contains i = false := by
  by_cases empty : loans.mutableRoots.isEmpty
  · exact fun _ _ => Std.HashMap.contains_of_isEmpty empty
  have enabled := Bool.eq_false_iff.mpr empty
  unfold access at ok
  cases place : c.places <;> simp only [place] at ok
  all_goals
    obtain ⟨_,_,ok⟩ := Result.bind_ok ok
    change (if !loans.mutableRoots.isEmpty && !restoresOctets op then _ else _) = _ at ok
    simp only [enabled,ordinary,Bool.not_false,Bool.true_and,if_true] at ok
    obtain ⟨_,loop,_⟩ := Result.bind_ok ok
    refine Result.each loop ?_
    intro i prev ack ran
    split at ran
    · obtain ⟨_,fail,_⟩ := Result.bind_ok ran
      have bad := located fail
      contradiction
    rename_i no
    cases ran
    exact ⟨⟨_,rfl⟩,Bool.eq_false_iff.mpr no⟩

def Protected (c : Config) (s : Live) (op : Op) :=
  ∀ i < s.size, c.slots[i]!.ty.isExclusiveView → ∀ pair ∈ (operands op).1, inspectedRole pair.1 → pair.2 ∉ s[i]!.parents

def held (c : Config) (s : Live) := if c.loanStates then SlotState.hasLoan s else fun _ => false

structure Inspection (c : Config) (pc : Nat) (s : Live) (op : Op) : Prop where
  accepted : ∃ out, transfer c.scope pc (held c s) s op = .ok out
  exclusive : c.loanStates → restoresOctets op = false → Protected c s op
  places : Disjoint c s op

theorem inspects (inv : Carries c v) (out : outcomes c pc v.live v.loans op = .ok (a,b)) :
    Inspection c pc v.live op := by
  obtain ⟨other,ok,_⟩ := transferred out
  have same : (if c.loanStates then v.loans.roots.contains else fun _ => false) = held c v.live := by
    unfold held
    split <;> try rfl
    funext key
    exact (inv.indexed (by assumption)).scan
  rw [same] at ok
  obtain ⟨_,read,_⟩ := Result.bind_ok out
  refine ⟨⟨_,ok⟩,fun enabled ordinary i hi unique pair mem examined parent => ?_,disjoint read inv.indexed⟩
  have contains := (inv.indexed enabled).exclusive.mpr ⟨i,hi,unique,parent⟩
  have no := checked_inputs read ordinary _ (input op pair mem examined)
  rw [no] at contains
  contradiction

theorem Confirmed.inspection (h : Confirmed c pc v) (cfg : Configured c)
    (read : c.code[pc]? = some (.step op y n)) :
    Inspection c pc (promote c (.step op y n) v).live op := by
  obtain ⟨carries,_,sent⟩ := h
  simp only [getElem!_def,read] at sent
  cases sent
  refine inspects (carries.promote ?_) (by assumption)
  obtain ⟨_,d,_,_,_,rfl⟩ := cfg
  exact setup_layout d

theorem Recorded.inspection (h : Recorded c report_ arrivals) (at_ : arrivals pc = some v)
    (read : c.code[pc]? = some (.step op y n)) :
    Inspection c pc (promote c (.step op y n) v).live op := by
  exact (h.checked _ _ at_).inspection h.trace.configured read

end Vive.Core.Check.Flow

