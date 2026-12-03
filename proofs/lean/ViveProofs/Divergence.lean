-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Divergence.Matching

/-!
VC-002, VC-015. Divergence of the serial Reference machine means that
one execution takes infinitely many instructions. A blocked provider has
no next step. A loop of unconditional jumps takes a step on each jump.
The relation quantifies over a single consistent sequence of provider
responses, even when several responses are possible at a call.
-/

namespace ViveProofs.Divergence
open Vive.Core Reference Reference.Machine
open Vive.Compiler.Correspondence Alignment

/-- The live machine immediately before a serial instruction. -/
structure Configuration (σ : Type) where
  frame : Machine.Frame
  stack : List Continuation
  memory : Memory
  host : σ

def Continues (p : Checked) (policy : RunPolicy) (oracle : Provider.Oracle σ)
    (s t : Configuration σ) : Prop :=
  Provider.Step p policy oracle s.frame s.stack s.memory s.host
    (.next t.frame t.stack t.memory) t.host

/-- Existence of an infinite sequence of successful transitions from this
    configuration. For a nondeterministic provider this is may-divergence. -/
def Diverges (p : Checked) (policy : RunPolicy) (oracle : Provider.Oracle σ)
    (start : Configuration σ) : Prop :=
  ∃ run : Nat → Configuration σ, run 0 = start ∧ ∀ n, Continues p policy oracle (run n) (run (n+1))

theorem Diverges.tail (d : Diverges p policy oracle s) :
    ∃ t, Continues p policy oracle s t ∧ Diverges p policy oracle t := by
  obtain ⟨run,rfl,next⟩ := d
  exact ⟨run 1,next 0,fun n => run (n+1),rfl,fun n => next (n+1)⟩

/-- To exhibit a stream, maintain a set of configurations that can always
    take one concrete step back into that set. -/
theorem Diverges.coinduct {live : Configuration σ → Prop} (initial : live s)
    (more : ∀ t, live t → ∃ u, Continues p policy oracle t u ∧ live u) :
    Diverges p policy oracle s := by
  let choose (t : {v // live v}) := more t.val t.property
  let next (t : {v // live v}) : {v // live v} :=
    ⟨Classical.choose (choose t), (Classical.choose_spec (choose t)).2⟩
  let stream : Nat → {v // live v} := Nat.rec ⟨s,initial⟩ (fun _ t => next t)
  exact ⟨fun n => (stream n).val, rfl, fun n => (Classical.choose_spec (choose (stream n))).1⟩

private theorem skipInfinite (d : Diverges p policy oracle ⟨⟨a,i,s⟩,ks,m,h⟩) (n : Nat) :
    Diverges p policy oracle ⟨⟨a,skip a n i,s⟩,ks,m,h⟩ := by
  induction n generalizing i with
  | zero => exact d
  | succ n ih =>
    unfold skip
    split
    · rename_i dst hit
      obtain ⟨⟨g,ls,u,k⟩,first,rest⟩ := d.tail
      change Provider.Step p policy oracle ⟨a,i,s⟩ ks m h (.next g ls u) k at first
      obtain ⟨eq,rfl⟩ := stepJump hit first
      cases eq
      exact ih rest
    · exact d

variable {σ : Type} {oracle : Provider.Oracle σ}

/-- Remember the pair of PCs immediately after the last matched
    instruction. On the target, any number of intervening jumps can have
    run. On the source, the witness still starts at the remembered PC. -/
private inductive Following (forward : Alignment.Certificate p q root)
    (backward : Alignment.Certificate q p root) (policy : RunPolicy) (oracle : Provider.Oracle σ) :
    Configuration σ → Prop where
  | after (here : Site p q forward.names a b i j) (there : Site q p backward.names b a j i)
      (ks : Stack p q forward.names a b left right) (ls : Stack q p backward.names b a right left)
      (d : Diverges p policy oracle ⟨⟨a,i,s⟩,left,m,h⟩) (steps : Nat) :
      Following forward backward policy oracle ⟨⟨b,skip b steps j,s⟩,right,m,h⟩

private theorem Following.more {forward : Alignment.Certificate p q root}
    (following : Following forward backward policy oracle start) :
    ∃ t, Continues q policy oracle start t ∧ Following forward backward policy oracle t := by
  cases following with
  | @after a b i j left right s m h here there ks ls d steps =>
    by_cases jump : ∃ dst, b.code[skip b steps j]? = some (.jump dst)
    · obtain ⟨dst,hit⟩ := jump
      refine ⟨_, ?_, .after here there ks ls d (steps+1)⟩
      rw [skipJump hit]
      exact jumpStep hit
    have action : Action b (skip b steps j) := fun dst hit => jump ⟨dst,hit⟩
    have sourceAction := actionTarget (siteSkip there steps) action
    rw [actionHere there here action]
    obtain ⟨⟨g,tail,n,k⟩,first,rest⟩ := (skipInfinite d a.code.size).tail
    obtain ⟨out,other,paired,rev⟩ := matchProductive forward backward here there ks ls first sourceAction
    cases paired with
    | next before saved =>
      cases rev with
      | next after parked =>
        refine ⟨_,?_,.after before after saved parked rest 0⟩
        exact other

theorem transfer (forward : Alignment.Certificate p q root) (backward : Alignment.Certificate q p root)
    (here : Site p q forward.names a b i j) (there : Site q p backward.names b a j i)
    (ks : Stack p q forward.names a b left right) (ls : Stack q p backward.names b a right left)
    (d : Diverges p policy oracle ⟨⟨a,i,s⟩,left,m,h⟩) :
    Diverges q policy oracle ⟨⟨b,j,s⟩,right,m,h⟩ :=
  Diverges.coinduct (Following.after here there ks ls d 0) (fun _ c => c.more)

/-- A Whole certificate preserves the existence of an infinite serial run
    in both directions for the same provider relation and initial state.
    Neither version needs a termination assumption or a bound on jumps. -/
theorem diverges_iff {v : Selection.Validation src linked graph named root}
    (cert : Whole.Certificate catalog v)
    (source : cert.meaning.findProc? root = some a) (selected : graph.findProc? root = some b) :
    Diverges cert.meaning policy oracle ⟨frame a args,[],m,h⟩ ↔
      Diverges graph policy oracle ⟨frame b args,[],m,h⟩ := by
  obtain ⟨here,there,eq⟩ := pairedEntry cert source selected args
  unfold frame
  rw [eq]
  exact ⟨transfer cert.forward cert.backward here there .nil .nil,
    transfer cert.backward cert.forward there here .nil .nil⟩

end ViveProofs.Divergence
