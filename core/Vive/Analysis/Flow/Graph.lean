-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
namespace Vive.Analysis

/-- Concrete visits to procedure blocks. The pass supplies the meaning of one
    edge (which may include a call/return) and of its abstract facts. -/
inductive Visit (step : Nat → σ → Nat → σ → Prop) (initial : σ) : Nat → σ → Prop where
  | entry : Visit step initial 0 initial
  | next : Visit step initial pc x → step pc x dst y → Visit step initial dst y

/-- Each outgoing edge carries the event observed on that outcome. -/
abbrev FlowGraph (ε : Type) := Array (List (Nat × ε))

/-- A repeated destination can still carry two different transitions.
    Combine the outcomes only if their labels agree as well. -/
@[inline] def FlowGraph.coalesce [DecidableEq ε] (edges : List (Nat × ε)) :=
  match edges with
  | [a,b] => if a = b then [a] else edges
  | _ => edges

abbrev FlowGraph.Step (g : FlowGraph ε) (permits : ε → σ → σ → Prop) (pc : Nat) (x : σ) (dst : Nat) (y : σ) :=
  ∃ e, (dst,e) ∈ g[pc]?.getD [] ∧ permits e x y

/-- A transfer can rebase a fact when its edge enters a loop header. -/
@[inline] def FlowGraph.transfer (g : FlowGraph ε) (update : Nat → ε → α → α) (pc : Nat) (facts : α) :=
  (g[pc]?.getD []).map fun (dst,e) => (dst,update dst e facts)

end Vive.Analysis
