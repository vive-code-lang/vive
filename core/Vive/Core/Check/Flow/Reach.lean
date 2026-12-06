-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.Flow.History

/-! Source checking expands exactly the feasible control-flow closure
    of entry. An expansion queues every feasible child, while a skipped
    input already has an earlier expansion at the same instruction. -/
namespace Vive.Core.Check.Flow

open Analysis.Worklist

def targets (c : Config) (pc : Nat) := enabled c pc c.code[pc]!

inductive Reaches (c : Config) : Nat → Prop where
  | entry : Reaches c 0
  | step : Reaches c i → k ∈ targets c i → Reaches c k

private def Covered (pending : List Edge) (table : Arrivals) (pc : Nat) :=
  (table pc).isSome ∨ pc ∈ pending.map Prod.fst

private structure Frontier (c : Config) (pending : List Edge) (table : Arrivals) : Prop where
  entry : Covered pending table 0
  sent : ∀ i, (table i).isSome → ∀ k ∈ targets c i, Covered pending table k
  path : ∀ k, Covered pending table k → Reaches c k

private theorem started : Frontier c [(0,input)] absent := by
  constructor
  · simp [Covered]
  · simp [absent]
  intro k hk
  simp [Covered,absent] at hk
  cases hk
  exact .entry

private theorem unqueue (was : (table pc).isSome) :
    Covered rest table i ↔ Covered ((pc,v) :: rest) table i := by
  by_cases eq : i = pc <;> simp [Covered,eq,was]

private theorem issue (t : Arrivals) (pc i : Nat) (v row : Payload) (sent rest : List Edge) :
    Covered (sent ++ rest) (install t pc row) i ↔ Covered ((pc,v)::rest) t i ∨ i ∈ sent.map Prod.fst := by
  by_cases eq : pc = i
  · simp [Covered,install,eq]
  simp only [Covered,install,if_neg eq,List.map_append,List.mem_append,List.map_cons,List.mem_cons]
  simp [Ne.symm eq,or_assoc,or_comm,or_left_comm]

private theorem Frontier.move (move : Move c a t b u) (ok : Frontier c a t) : Frontier c b u := by
  cases move with
  | @skip pc t v rest skipped_ =>
    obtain ⟨_,old,_⟩ := skipped skipped_
    obtain ⟨_,present,_⟩ := prior_hit old
    have here : (t pc).isSome := by simp [present]
    have equiv (i) := unqueue (i := i) (v := v) (rest := b) here
    exact ⟨(equiv _).mpr ok.entry,fun i h k hk => (equiv _).mpr (ok.sent i h k hk),
      fun k h => ok.path k ((equiv k).mp h)⟩
  | @issue pc t v next additions rest _ sent =>
    have reached := ok.path pc (.inr List.mem_cons_self)
    have edges : additions.map Prod.fst = targets c pc := sent.enabled
    have perm := (arrange_perm c additions rest).map Prod.fst
    have status (i) : Covered (arrange c additions rest) (install t pc next) i ↔
        Covered ((pc,v)::rest) t i ∨ i ∈ additions.map Prod.fst := by
      simpa only [Covered,perm.mem_iff] using issue t pc i v next additions rest
    simp only [edges] at status
    constructor
    · exact (status _).mpr (.inl ok.entry)
    · intro i h k hk
      by_cases eq : pc = i
      · exact (status _).mpr (.inr (eq.symm ▸ hk))
      simp [install,eq] at h
      exact (status _).mpr (.inl (ok.sent i h k hk))
    intro k seen
    rcases (status _).mp seen with h | h
    · exact ok.path k h
    exact .step reached h

private theorem Frontier.exact (ok : Frontier c [] table) : (table pc).isSome ↔ Reaches c pc := by
  constructor
  · exact fun h => ok.path _ (.inl h)
  intro path
  induction path with
  | entry => simpa [Covered] using ok.entry
  | step _ h ih => simpa [Covered] using ok.sent _ ih _ h

/-- After a successful run there is a final expanded input exactly
    at the PCs reached from entry by the enabled edges of the source
    flow configuration. This applies with either memoization policy. -/
theorem reaches_iff (run : Run (visit c summary) [(0,input)] (empty c.code.size) history (.ok out)) :
    (latest c history pc).isSome ↔ Reaches c pc := by
  have all := maintain_inputs (Frontier c) run started (fun _ _ _ _ => Frontier.move)
  exact all.exact

end Vive.Core.Check.Flow
