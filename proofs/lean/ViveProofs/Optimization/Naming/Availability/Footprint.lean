-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Optimization.Naming.Availability.Paint

/-! Primitive reads are occupied. Definitions agree with occupancy on both exits. -/
namespace ViveProofs.Optimization.Naming.Availability
open Vive.Core SSA SSA.Builder
open Vive.Core.Typing

def eval (labels : Value → Bool) (before : Dynamic.Store Bool) : Definition → Bool
  | .value v => labels v
  | .copy i => before i

/-- These are the only labels an ordinary instruction can produce. -/
structure Ordinary (labels : Value → Bool) (pc : Nat) : Prop where
  vacancy : labels .vacant = false
  literal : ∀ n, labels (.literal n) = true
  boolean : ∀ b, labels (.boolean b) = true
  result : ∀ i side, labels (.result pc i side) = true

private theorem provided (color : Ordinary labels pc) (need : Needs f op) :
    eval labels (mark f) (provide deferred pc op i) = true := by
  unfold provide
  split <;> first | exact color.literal _ | exact color.boolean _ | exact color.result _ _ | skip
  · unfold literalValue
    split <;> first | exact color.result _ _ | exact color.literal _
  · exact (present _).mpr (need.2 _ List.mem_cons_self)
  · exact (present _).mpr (need.1 _ (List.mem_cons_of_mem _ List.mem_cons_self) trivial)
  split
  · exact color.result _ _
  exact (present _).mpr (need.1 _ List.mem_cons_self trivial)

def ReadsOf (e : SiteEffects) (s : Dynamic.Store Bool) := ∀ i ∈ e.reads, s i = true

structure Evidence (labels : Value → Bool) (a b : Dynamic.Store Bool) (e : SiteEffects) : Prop where
  reads : ReadsOf e a
  stores : ∀ i v, (i,v) ∈ e.success → b i = eval labels a v
  refusal : ∀ i v, (i,v) ∈ e.refusal → a i = eval labels a v ∧ ∃ u, (i,u) ∈ e.success

private theorem Evidence.read (h : Evidence labels a b e) (yes : a i) :
    Evidence labels a b {reads := e.reads.insert i, success := e.success, refusal := e.refusal} :=
  ⟨fun j mem => (List.mem_insert_iff.mp mem).elim (fun eq => eq ▸ yes) (h.reads j),h.stores,h.refusal⟩

private theorem Evidence.write (h : Evidence labels a b e) (yes : b i = eval labels a d) :
    Evidence labels a b {reads := e.reads, success := (i,d) :: e.success, refusal := e.refusal} := by
  refine ⟨h.reads,?_,?_⟩
  · intro j v mem
    rcases List.mem_cons.mp mem with eq | tail
    · cases eq; exact yes
    exact h.stores _ _ tail
  intro j v mem
  obtain ⟨ok,u,hit⟩ := h.refusal _ _ mem
  exact ⟨ok,u,List.mem_cons_of_mem _ hit⟩

private theorem Evidence.restore (h : Evidence labels a b e) (color : Ordinary labels pc)
    (live : a i) (next : b i) :
    Evidence labels a b (e.define i true (.value (.result pc i true)) (.value (.result pc i false))) := by
  have yes := (h.read live).write (d:=.value (.result pc i true)) (next.trans (color.result _ _).symm)
  refine ⟨yes.reads,yes.stores,?_⟩
  intro j v mem
  rcases List.mem_cons.mp mem with eq | tail
  · cases eq
    exact ⟨live.trans (color.result _ _).symm,_,List.mem_cons_self⟩
  exact yes.refusal _ _ tail

private def Sub (op : Vive.Core.Op) (ps : Traversal.Indices) :=
  ps.1 ⊆ (operands op).1 ∧ ps.2 ⊆ (operands op).2

private theorem slot (s : Sub op ((role,i)::ps.1,ps.2)) : Sub op ps ∧ (role,i) ∈ (operands op).1 :=
  ⟨⟨fun _ mem => s.1 (List.mem_cons_of_mem _ mem),s.2⟩,s.1 List.mem_cons_self⟩

private theorem register (s : Sub op (ps.1,i::ps.2)) : Sub op ps ∧ i ∈ (operands op).2 :=
  ⟨⟨s.1,fun _ mem => s.2 (List.mem_cons_of_mem _ mem)⟩,s.2 List.mem_cons_self⟩

theorem evidence (prim : Primitive op) (color : Ordinary labels pc) (ty : HasOperands g op)
    (width : f.size = g.slots.size) (ok : Check.transfer c pc (SlotState.hasLoan f) f op = .ok out) (r : ReadMap) :
    Evidence labels (mark f) (mark (result g f (r.operation op) true)) (footprint deferred pc (.step op y n) rets clean calls keep) := by
  let holds := Evidence labels (mark f) (mark (result g f (r.operation op) true))
  have need := checked ok
  have puts i (h : Gains op i) : mark (result g f (r.operation op) true) i = eval labels (mark f) (provide deferred pc op i) :=
    (gained prim ty width ok r h).trans (provided color need).symm
  have takes i (h : Loses op i) : mark (result g f (r.operation op) true) i = eval labels (mark f) (.value .vacant) :=
    (lost prim ty width r h).trans color.vacancy.symm
  suffices sub : Sub op (operands op) → holds (footprint deferred pc (.step op y n) rets clean calls keep) from
    sub ⟨fun _ => id,fun _ => id⟩
  simp only [footprint,Id.run,Id.bind_eq,Id.pure_eq]
  split <;> try contradiction
  split <;> try contradiction
  apply Operation.foldOperands_rel op (fun (e : SiteEffects) (ps : Traversal.Indices) => Sub op ps → holds e)
  · exact fun _ => ⟨by simp [ReadsOf],by simp,by simp⟩
  · intro role i e ps ih h
    obtain ⟨sub,mem⟩ := slot h
    have prev := ih sub
    have read (yes : Requested role) := (present _).mpr (need.1 _ mem yes)
    cases role
    case actual => exact (Primitive.local_ op prim i mem).elim
    case read => exact prev.read (read trivial)
    case address =>
      have live := read trivial
      have inside : i < f.size := width ▸ ty.2.1 _ mem
      dsimp only []
      split <;> (try split) <;> try exact prev.read live
      all_goals
        refine prev.restore color live (kept prim r inside live ?_)
        simp [Loses,Traversal.operands_eq,Operation.traverse,StateT.run_bind,StateT.run_pure,Traversal.recordSlot_run]
    case write => exact prev.write (puts _ (.inl mem))
    case update => exact (prev.read (read trivial)).write (puts _ (.inr mem))
    case take => exact (prev.read (read trivial)).write (takes _ (.inl mem))
    case clear => exact prev.write (takes _ (.inr mem))
  intro arg e ps ih h
  cases arg
  · exact ih h
  obtain ⟨sub,mem⟩ := register h
  have prev := ih sub
  have live := (present _).mpr (need.2 _ mem)
  dsimp only []
  split <;> (try split) <;> try exact prev.read live
  all_goals
    refine prev.restore color live (kept prim r (width ▸ (ty.2.2 _ mem).1) live ?_)
    simp [Loses,Traversal.operands_eq,Operation.traverse,StateT.run_bind,StateT.run_pure,Traversal.recordSlot_run,Traversal.recordArg_run]

end ViveProofs.Optimization.Naming.Availability
