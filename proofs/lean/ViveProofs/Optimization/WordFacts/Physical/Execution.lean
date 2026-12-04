-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Optimization.WordFacts.Physical.Closure
import ViveProofs.Optimization.WordFacts.Physical.History

namespace ViveProofs.Optimization.WordFacts.Physical
open Vive.Core SSA SSA.WordFacts

open Reference (Slots)
open Vive.Analysis (Visit)
variable {c : Context} {plan : CallFrame.Plan} {pc : Nat} {s initial : Slots}

theorem Identity.current (cert : Identity c plan extras) (start : Admits c initial)
    (reached : Visit (Step plan c.p) initial pc s) : pc ∈ cert.path.live ∧ Present c pc s cert.needs := by
  induction reached with
  | entry => exact ⟨cert.path.first,fun d mem at_ => (cert.from_ d mem).initial at_ _ start⟩
  | @next before _ dst _ _ step ih =>
    obtain ⟨live,holds⟩ := ih
    obtain ⟨site,exit,found,arc,transfer⟩ := step
    have edge : (dst,exit) ∈ arcs c before := by simpa only [arcs,found,Option.elim_some] using arc
    rw [←located found] at transfer
    refine ⟨cert.path.closed _ live _ edge,fun d mem hd => ?_⟩
    subst dst
    exact (cert.from_ d mem).edge _ live exit edge _ _ holds transfer

theorem Identity.requested (cert : Identity c plan extras) (start : Admits c initial)
    (reached : Visit (Step plan c.p) initial pc s) : Present c pc s (requests c.p.graph pc) := by
  obtain ⟨live,found⟩ := cert.current start reached
  intro d needed here
  by_cases ok : automatic c d
  · exact automatic_value ok
  · exact found _ (cert.roots pc live _ needed ok) here

def AtFrame (c : Context) (pc : Nat) (s : Slots) := Present c pc s (requests c.p.graph pc)

theorem Identity.history (cert : Identity c plan extras) (valid : CallFrame.validates p plan)
    (trace : Reference.Provider.History p policy supply c.p initial pc s) (start : Admits c initial) :
    AtFrame c pc s := cert.requested start (visits valid trace)

variable (here_ : AtFrame c pc s)
include here_

theorem AtFrame.slot (got : Has s i x) (acc : Accurate c cache) :
    Matches ((slotAt c pc i).run' cache) x :=
  (slotAt_sound _ _ _ _ acc).2 _ (Present.occupies here_ got)

theorem AtFrame.operand (at_ : (here c pc).instruction = .step op y n)
    (arg : w ∈ Memo.operands op) (got : ReadsAt (here c pc) s w x) : Reads (At c pc) w x :=
  read (Present.inputs here_ at_) arg got

theorem AtFrame.word (at_ : (here c pc).instruction = .step op y n)
    (arg : w ∈ Memo.operands op) (got : ReadsAt (here c pc) s w x) (acc : Accurate c cache) :
    Matches ((wordFacts c w).run' cache) x ∧ Matches ((factsAt c pc w).run' cache) x :=
  let value := here_.operand at_ arg got
  ⟨(wordFacts_sound _ _ _ acc).2 _ (unguard value),(factsAt_sound _ _ _ _ acc).2 _ value⟩

theorem AtFrame.named (at_ : (here c pc).instruction = .step op y n)
    (arg : .use v ∈ Memo.operands op) (got : Has s ((here c pc).homeOf v) x) (acc : Accurate c cache) :
    Matches ((known c v).run' cache) x := (here_.word at_ arg got acc).1


theorem AtFrame.take (at_ : (here c pc).instruction = .step (.cmp cmp a b) i j)
    (answer : Decides c pc cmp a b flag) (pick : flag = some direction)
    (l : ReadsAt (here c pc) s a x) (r : ReadsAt (here c pc) s b y) : cmp.eval x y = direction :=
  answer _ _ _ pick (here_.operand at_ (.tail _ (.head _)) l) (here_.operand at_ (.head _) r)
    (Present.tracks here_ at_ l r)

theorem AtFrame.comparison (at_ : (here c pc).instruction = .step (.cmp cmp a b) i j)
    (acc : Accurate c cache) (pick : (comparisonAt c pc cmp a b).run' cache = some direction)
    (l : ReadsAt (here c pc) s a x) (r : ReadsAt (here c pc) s b y) : cmp.eval x y = direction :=
  here_.take at_ (comparisonAt_sound _ _ _ _ _ _ acc).2 pick l r

/-- A selected decision determines the actual next edge of the
reference machine at every visit, including a loop backedge. -/
theorem AtFrame.selected (tag : Tagged c pc direction)
    (site : c.p.code[pc]? = some (.step op i j)) (raw : Reference.runOp policy s m op = .ok out) :
    out.ok = direction := by
  obtain ⟨cmp,a,b,_,_,ins,known⟩ := tag
  obtain ⟨u,fetch,body⟩ := Option.map_eq_some.mp ins
  rw [SSA.fetch,fetch] at site
  have eq := lowered body (Option.some.inj site)
  rw [←eq] at raw
  obtain ⟨_,x,y,left,right,took⟩ := Range.cmp_values raw
  rw [←located fetch] at body left right
  exact took.trans (here_.take body known rfl left right)

theorem AtFrame.decision (acc : Accurate c cache) (chosen : (decisions c cache).1[pc]? = some direction)
    (site : c.p.code[pc]? = some (.step op i j)) (raw : Reference.runOp policy s m op = .ok out) :
    out.ok = direction := here_.selected ((decisions_sound c _ acc).2 _ _ chosen) site raw

end ViveProofs.Optimization.WordFacts.Physical
