-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.FrameOccupancy.Composition.Reader
import Vive.Core.Declarations.Linked
import Vive.Compiler.Correspondence.Alignment
import Vive.Compiler.Optimization.Reader

/-! Validate the optimizer's output against its input. An alignment follows
the reachable instruction pairs in both directions, including through
recursive calls and inserted or shortened chains of jumps. A projection
can hide private locals whose pure writes disappear. -/

namespace Vive.Compiler.Optimization
open Core Reference Correspondence

/-- Evidence of an unchanged sequence of ordinary operations. Both graphs
resolve the entry to a body, and every reached provider has the same contract. -/
structure Exact (p q : Checked) (root : String) where
  local_ : (p.findProc? root).any (·.decl.nativeLeaf.isNone) = true
  forward : Alignment.Certificate p q root
  backward : Alignment.Certificate q p root

def align (p q : Checked) (root : String) : Result (Exact p q root) := do
  if h : (p.findProc? root).any (·.decl.nativeLeaf.isNone) then
    return ⟨h, ← Alignment.certify p q root, ← Alignment.certify q p root⟩
  throw s!"no local body for '{root}'"

/-- The complete return frame, refusal bit, final memory and provider state
are preserved. A fault retains its terminal memory, including unwind effects. -/
theorem Exact.run (cert : Exact p q root)
    (left : p.findProc? root = some a) (right : q.findProc? root = some b) :
    (∃ r, Provider.Execution p policy oracle (Machine.frame a args) [] m s r n t ∧ Link.outcome r = v) ↔
    (∃ r, Provider.Execution q policy oracle (Machine.frame b args) [] m s r n t ∧ Link.outcome r = v) := by
  have source : a.decl.nativeLeaf = none := by simpa only [left, Option.any_some, Option.isNone_iff_eq_none] using cert.local_
  obtain ⟨_, _, before, after, pair⟩ := cert.forward.lookup root cert.forward.rootMem
  cases Option.some.inj (left.symm.trans before)
  cases Option.some.inj (right.symm.trans after)
  have target := pair.header.2.1.symm.trans source
  constructor
  · rintro ⟨r, ran, same⟩
    obtain ⟨other, match_, eq⟩ := cert.forward.run left right source ran
    exact ⟨other, match_, eq.symm.trans same⟩
  · rintro ⟨r, ran, same⟩
    obtain ⟨other, match_, eq⟩ := cert.backward.run right left target ran
    exact ⟨other, match_, eq.symm.trans same⟩

inductive Certificate (p q : Checked) (root : String) (mode : Assumptions := .frame) where
  | exact (aligned : Exact p q root)
  | projected (checked : Evidence ⟨p.declarations, mode⟩ p q root)

open FrameOccupancy

abbrev Frames (p : Checked) (root : String) :=
  Except Failure (Composition.Certificate p.declarations p root true)

def projectWith (p q : Checked) (root : String) (frames : Thunk (Frames p root)) (choices : List Worker) (mode : Assumptions) :
    Except Failure (Certificate p q root mode) := do
  let workers ← checkProjection ⟨p.declarations,mode⟩ p q root choices
  if h : mode = .unrestricted then
    if widths : Widths p then return .projected ⟨workers,.widths h widths⟩
    throw ⟨root,none,"cannot establish the width of a called frame"⟩
  else return .projected ⟨workers,.frames h (← frames.get)⟩

def validate (p q : Checked) (root : String)
    (frames : Thunk (Frames p root) := Thunk.mk fun _ => Composition.certifySupplied p.declarations p root)
    (choices : List Worker := []) (mode : Assumptions := .frame) :
    Except Failure (Certificate p q root mode) := do
  if let .ok aligned := align p q root then return .exact aligned
  projectWith p q root frames choices mode

def providerFree (p : Checked) := p.procs.all (·.decl.nativeLeaf.isNone)

/-- Find the weakest reply contract under which this graph validates. -/
def inspectGraph (p q : Checked) (root : String)
    (frames : Thunk (Frames p root) := Thunk.mk fun _ => Composition.certifySupplied p.declarations p root)
    (picks : List Worker := []) :
    Except Failure ((mode : Assumptions) × Certificate p q root mode) := do
  if let .ok aligned := align p q root then return ⟨.frame,.exact aligned⟩
  let modes := if providerFree p then [Assumptions.frame,.unrestricted] else [.unrestricted,.frame]
  for mode in modes do
    if let .ok cert := projectWith p q root frames picks mode then return ⟨mode,cert⟩
  return ⟨.byValue,← projectWith p q root frames picks .byValue⟩

/-- Alignment requires the same foreign replies. A projection can also
rely on the selected reply contract to justify a deleted read or a substitution. -/
def Certificate.requires {p q : Checked} {root : String} (cert : Certificate p q root mode)
    (args : Slots) (oracle : Provider.Oracle σ) : Prop :=
  match cert with
  | .exact _ => True
  | .projected _ =>
    (∀ proc, p.findProc? root = some proc → Composition.Inputs p.records proc.decl args) ∧
      Provider.Supplies p oracle (mode.grant p)

theorem Certificate.requires_of (cert : Certificate p q root mode) (entry : p.findProc? root = some proc)
    (inputs : Composition.Inputs p.records proc.decl args)
    (supply : Provider.Supplies p oracle (mode.grant p)) : cert.requires args oracle := by
  cases cert with
  | exact _ => trivial
  | projected _ => exact ⟨fun _ found => by cases Option.some.inj (found.symm.trans entry); exact inputs,supply⟩

theorem supplies (local_ : providerFree p) : Provider.Supplies p oracle contract := by
  intro name proc leaf resolved native
  have member := List.mem_of_find?_eq_some (Provider.resolved resolved)
  have absent := List.all_eq_true.mp local_ proc member
  simp [native] at absent

def Outcome (g : Checked) (name : String) (policy : RunPolicy) (oracle : Provider.Oracle σ)
    (args : Slots) (m : Memory) (s : σ) (v : Option (Bool × List (Option Value))) (n : Memory) (t : σ) : Prop :=
  ∃ proc r, g.findProc? name = some proc ∧ Provider.Execution g policy oracle (Machine.frame proc args) [] m s r n t ∧
    observed proc.decl.args.length r = v

private theorem ofOutcome (found : p.findProc? name = some a) :
    Outcome p name policy oracle args m s v n t ↔
      ∃ r, Provider.Execution p policy oracle (Machine.frame a args) [] m s r n t ∧ observed a.decl.args.length r = v := by
  unfold Outcome
  rw [found]
  simp

theorem Exact.outcomes (cert : Exact p q root) :
    Outcome p root policy oracle args m s v n t ↔ Outcome q root policy oracle args m s v n t := by
  obtain ⟨a,b,l,r,body⟩ := cert.forward.lookup root cert.forward.rootMem
  rw [ofOutcome l,ofOutcome r,←body.header.1.1]
  constructor
  · rintro ⟨out,ran,seen⟩
    obtain ⟨new,matched,same⟩ := (cert.run l r).mp ⟨out,ran,rfl⟩
    exact ⟨new,matched,by simpa only [observed_eq,same] using seen⟩
  · rintro ⟨out,ran,seen⟩
    obtain ⟨new,matched,same⟩ := (cert.run l r).mpr ⟨out,ran,rfl⟩
    exact ⟨new,matched,by simpa only [observed_eq,same] using seen⟩

/-- Each graph permits exactly the same serial completions, including
the entire public frame, the provider state and memory after cleanup. -/
theorem Certificate.outcomes (cert : Certificate p q root mode) (req : cert.requires args oracle) :
    Outcome p root policy oracle args m s v n t ↔ Outcome q root policy oracle args m s v n t := by
  cases cert with
  | exact aligned => exact aligned.outcomes
  | projected checked =>
    obtain ⟨a,b,l,r,⟨body⟩⟩ := checked.workers.lookup (.ordinary root) checked.workers.rootMem
    change p.findProc? root = some a at l
    change q.findProc? root = some b at r
    rw [ofOutcome l,ofOutcome r,←body.layout.1]
    exact checked.run l (req.1 a l) req.2 r

/-- For a projection justified by the observed scalar writes alone,
the foreign service may modify every returned slot and its own state.
The same service is used on both sides. -/
theorem Certificate.unrestricted (cert : Certificate p q root .unrestricted)
    (entry : p.findProc? root = some proc) (inputs : Composition.Inputs p.records proc.decl args) :
    Outcome p root policy oracle args m s v n t ↔ Outcome q root policy oracle args m s v n t :=
  cert.outcomes (cert.requires_of entry inputs (by
    intro _ _ _ _ _ _ _ _ _ _ _
    trivial))

end Vive.Compiler.Optimization
