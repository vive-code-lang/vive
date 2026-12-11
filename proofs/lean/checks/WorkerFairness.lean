-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Declarations.Linked
import Lean
import Vive.Compiler.Load
import Vive.Core.KeyLower
import ViveProofs.Concurrency.Fairness
import Vive.Core.Reference.Interleaving.Waiting.Network.Completion

/-! A nested stream launches a marker beside a receiver at tick 3.
    Under the stock clock, the writer runs at ticks 4 and 6, the
    receiver at 5, and the marker at 7. It returns 23 at tick 11. Both the
    first-turn and the two-turn completion bounds are tight. -/
open Vive.Core Reference Interleaving
open Scheduler (Task World Activation)
open ViveProofs.Concurrency
open Fairness
open Vive.Compiler.Correspondence.Scheduling (phase)

private def path := [true,true]
private def args (q : CheckedProc) : Slots := Array.replicate q.decl.args.length none
private def initial (q : CheckedProc) := Runnable.boot q (args q) {}

private def busy (p : Checked) (t : Task) (w : World) :=
  (List.range 4).all fun i => (Schedule.run p {} {} t w (List.range' 4 i)).toOption.any fun x => decide (Busy path x.1)

private theorem earlier (all : busy p t w) (lt : wait < 3) (ran : Schedule.run p {} {} t w (List.range' 4 wait) = .ok (u,v)) :
    ¬Picks (4+wait) path u := by
  have here := List.all_eq_true.mp all wait (List.mem_range.mpr (show wait < 4 by omega))
  rw [ran] at here
  have h : Busy path u := of_decide_eq_true here
  intro picked
  have tight := h.tight (wait := wait) picked
  change 4 ≤ wait + 1 at tight
  omega

private def marked : Task → Bool
  | .returned (.returned true slots) .. => (readArg slots (.reg 0)).toOption == some 23
  | _ => false

private def working (p : Checked) (t : Task) (w : World) :=
  (List.range 8).all fun i => (Schedule.run p {} {} t w (List.range' 4 i)).toOption.any fun x =>
    (Routing.subtree path x.1).any fun child => decide (phase child = .live)

private def Completion (p : Checked) (t : Task) (w : World) :=
  ∃ last after child, Schedule.run p {} {} t w (List.range' 4 8) = .ok (last,after) ∧
    Routing.subtree path last = some child ∧ marked child

private theorem finishes {c : External.Plan p "main"} (need : External.Needs c.method p c.root (args c.root) {} (fun _ => 0))
    (closed : External.closed p c.names)
    (ran : Schedule.run p {} {} (initial c.root).1 (initial c.root).2 (List.range 4) = .ok (t,w))
    (here : Routing.subtree path t = some child) (f : Finish p {} {} child)
    (turns : f.turns = 2) (live : working p t w) (correct : marked f.target) : Completion p t w := by
  obtain ⟨n,lt,_,_,run,find⟩ := f.stock need closed ran here 4
  rw [turns] at lt
  change n ≤ 8 at lt
  have eq : n = 8 := by
    by_cases enough : n < 8
    · have busy := List.all_eq_true.mp live n (List.mem_range.mpr enough)
      simp [run,find,Except.toOption,Option.any] at busy
      exact (f.terminal busy).elim
    · omega
  subst n
  exact ⟨_,_,_,run,find,correct⟩

private def Claim (p : Checked) (q : CheckedProc) :=
  ∃ t w a, Schedule.run p {} {} (initial q).1 (initial q).2 (List.range 4) = .ok (t,w) ∧
    Routing.subtree path t = some (.active a) ∧ a.frame.proc.decl.name = "mark" ∧
    Completion p t w ∧ First p {} {} path (.active a) t w 4 ∧
    ∀ {wait u v}, wait < 3 → Schedule.run p {} {} t w (List.range' 4 wait) = .ok (u,v) → ¬Picks (4+wait) path u

private theorem needs (c : External.Plan p "main") (typed : Vive.Compiler.Service.entry p = .ok (q,g))
    (regular : c.method = External.Method.regular) :
    External.Needs c.method p c.root (args c.root) {} (fun _ => 0) := by
  cases (Authority.entry_spec typed).root.symm.trans c.resolved
  rw [regular]
  exact ⟨(Waiting.Network.entry_inputs typed).2,trivial⟩

private def check (p : Checked) (c : External.Plan p "main") : Option (PLift (Claim p c.root)) :=
  match typed : Vive.Compiler.Service.entry p with
  | .error _ => none
  | .ok _ =>
    if ok : c.method = External.Method.regular ∧ External.closed p c.names then
      match ran : Schedule.run p {} {} (initial c.root).1 (initial c.root).2 (List.range 4) with
      | .error _ => none
      | .ok (t,w) =>
        match at_ : Routing.subtree path t with
        | some (.active a) => do
          let f ← estimate? p {} {} w 2 (.active a)
          if here : a.frame.proc.decl.name = "mark" ∧ busy p t w then
            if outcome : f.turns = 2 ∧ working p t w ∧ marked f.target then
              let need := needs c typed ok.1
              let end_ := finishes need ok.2 ran at_ f outcome.1 outcome.2.1 outcome.2.2
              return ⟨t,w,a,ran,at_,here.1,end_,stock need ok.2 ran at_ rfl 4,earlier here.2⟩
          none
        | _ => none
    else none

run_cmd
  let p ← Vive.Compiler.load "../../core/design/protocol-obligations/fifo-progress/nested-stream.vive"
  let (graph,_) ← IO.ofExcept (p.prepareRoots "main")
  let c ← IO.ofExcept (External.certify graph.declarations graph "main")
  unless (check graph c).isSome do
    throwError "expected a depth-two marker to receive its first turn at tick 7"
