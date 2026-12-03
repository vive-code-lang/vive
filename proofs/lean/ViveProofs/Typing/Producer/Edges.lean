-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Typing.Producer.Simulation

/-! A windowed call emits one refusal input for its preflight and
    its callee's ordinary refusal. The source join is their least
    common context under the chosen solution. -/
namespace ViveProofs.Typing.Producer

open Vive.Core Vive.Core.Typing
open Vive.Core.Check.Flow (Payload Config branches child)

def windowed : Op → Bool
  | .call _ _ _ (_::_) => true
  | _ => false

theorem windowed_eq (op : Op) (r : ReadMap) : windowed (r.operation op) = windowed op := by
  cases op <;> try rfl
  case destination op | object op | host op | protocol op | bank op => cases op <;> rfl
  case call n ts args ws =>
    rw [Allocation.map_call]
    cases ws <;> simp [windowed]

private theorem window_refuses (h : windowed op) : refuses g pc p op := by
  unfold windowed at h
  split at h <;> try contradiction
  unfold refuses
  cases p.vacancy <;> rfl

private theorem window_next (h : windowed op) : Next g pc p (.step op y n) n p := by
  unfold windowed at h
  split at h <;> try contradiction
  exact .preflight (by simp)

private theorem next_cases (edge : Next g pc p (.step op y n) k u) :
    (k = y ∧ u = advance g p op true) ∨
      (refuses g pc p op ∧ k = n ∧ u = advance g p op false) ∨
      (windowed op ∧ k = n ∧ u = p) := by
  cases edge with
  | success => exact .inl ⟨rfl,rfl⟩
  | refusal ok => exact .inr (.inl ⟨ok,rfl,rfl⟩)
  | @preflight ws _ _ _ _ _ live =>
    cases ws <;> first | contradiction | exact .inr (.inr ⟨rfl,rfl,rfl⟩)

def Failed (slots : Array Slot) (op : Op) (before declared received : Frame) :=
  if windowed op then ∃ t, Check.joinLive slots before declared = .ok t ∧ received = t.getD before
  else received = declared

theorem failed (run : Check.Flow.Refusal slots op before declared received) :
    Failed slots op before declared received := by
  cases op <;> try exact run
  rename_i n ts args ws
  cases ws <;> exact run

private structure Ends (g : Env) (code : Array Instr) (upper : Flow.AtPC) (pc : Nat)
    (p : Point) (op : Op) (y n : Nat) (a b : Frame) : Prop where
  success : Under g code upper y a ∧ Fits g (advance g p op true).frame a
  refusal : refuses g pc p op → Under g code upper n b ∧ Fits g (advance g p op false).frame b
  preflight : windowed op → Fits g p.frame b

private theorem ends (slot : Check.Join.Aligned g slots) (spec : Flow.Solution g code upper)
    (here : upper pc = some v) (fit : Weaker g p v) (ins : code[pc]? = some (.step op y n))
    (aOut : a = (advance g p op true).frame) (bOut : Failed slots op p.frame (advance g p op false).frame b) :
    Ends g code upper pc p op y n a b := by
  subst a
  have yes := Under.next spec here fit ins .success
  have no (allowed : refuses g pc p op) := Under.next spec here fit ins (.refusal allowed)
  unfold Failed at bOut
  split at bOut
  · rename_i win
    obtain ⟨t,hit,rfl⟩ := bOut
    obtain ⟨input,left,right⟩ := Under.join spec slot (Under.next spec here fit ins (window_next win))
      (no (window_refuses win)) hit
    exact ⟨⟨yes,Fits.refl yes.width⟩,fun _ => ⟨input,right⟩,fun _ => left⟩
  subst b
  exact ⟨⟨yes,Fits.refl yes.width⟩,fun h => ⟨no h,Fits.refl (no h).width⟩,by intro h; contradiction⟩

theorem Step.branches (c : Config) (raw : Op) (current : Payload)
    (slot : Check.Join.Aligned g c.slots) (spec : Flow.Solution g code upper)
    (here : upper pc = some v) (fit : Weaker g p v) (ins : code[pc]? = some (.step op y n))
    (matches_ : c.possible pc raw = refuses g pc p op)
    (aOut : a = (advance g p op true).frame) (bOut : Failed c.slots op p.frame (advance g p op false).frame b) :
    Step g code upper pc p (.step op y n) (Check.Flow.branches c pc current raw y n a b) := by
  have proof := ends slot spec here fit ins aOut bOut
  have yes : (y,child c current raw a) ∈ Check.Flow.branches c pc current raw y n a b := by
    unfold Check.Flow.branches
    split <;> simp
  have no (allowed : refuses g pc p op) : (n,child c current raw b) ∈ Check.Flow.branches c pc current raw y n a b := by
    simp [Check.Flow.branches,matches_,allowed]
  constructor
  · intro e mem
    unfold Check.Flow.branches at mem
    rw [matches_] at mem
    split at mem
    · rename_i allowed
      rcases List.mem_cons.mp mem with rfl | mem
      · exact (proof.refusal allowed).1
      cases List.mem_singleton.mp mem
      exact proof.success.1
    cases List.mem_singleton.mp mem
    exact proof.success.1
  intro k result edge
  rcases next_cases edge with ⟨rfl,rfl⟩ | ⟨allow,rfl,rfl⟩ | ⟨win,rfl,rfl⟩
  · exact ⟨_,yes,rfl,proof.success.2⟩
  · exact ⟨_,no allow,rfl,(proof.refusal allow).2⟩
  exact ⟨_,no (window_refuses win),rfl,proof.preflight win⟩

end ViveProofs.Typing.Producer
