-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Interleaving.Worker
import Vive.Core.Reference.Scheduler
import Vive.Core.Reference.ParallelReturn

namespace Vive.Core.Reference.Interleaving
open Scheduler (Activation World Task)

private theorem hit {q : CheckedProc} {pc : Nat} {ins : Instr} (site : q.code[pc]? = some ins) : q.code[pc]! = ins := by
  simp only [Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,site,Option.getD_some]

private theorem Rule.runs {a : Activation} (rule : Rule entry row op edges)
    (atPC : a.frame.proc.code[a.frame.pc]? = some (.step op y n))
    (ran : runOp policy a.frame.slots w.memory op = .ok out) :
    ∃ banks, Scheduler.active p cfg policy a w = .ok
      (.active {a with frame := {a.frame with pc := if out.ok then y else n, slots := out.slots}, banks},
       {w with memory := out.mem}) := by
  have selected := hit atPC
  cases rule <;>
    simp [Scheduler.active,Scheduler.advanceFrame,selected,Machine.advance,atPC,ran,bind,Except.bind,pure,Except.pure]
  case release => split <;> exact ⟨_,rfl⟩

structure Arrived (p : Checked) (policy : RunPolicy) (q : CheckedProc) (args slots : Slots) (ok : Bool) : Prop where
  finished : Finished p q args slots ok
  path : ∃ pc, History p policy q (entrySlots q args) pc slots ∧ q.code[pc]? = some (.ret ok)

/-- A launched worker has no foreign stack or protocol interactions.
    An ordinary return still owns all its outputs until the join. -/
inductive Held (policy : RunPolicy) (c : Worker p q) (args : Slots) (grants : Standard.Local) : Task → Prop where
  | running (state : Active c args pc slots) (path : History p policy q (entrySlots q args) pc slots) :
      Held policy c args grants (.active ⟨⟨q,pc,slots⟩,[],grants,banks,[]⟩)
  | done (state : Arrived p policy q args slots ok) :
      Held policy c args grants (.returned (.returned ok slots) grants banks)

theorem Held.step {c : Worker p q} (current : Held policy c args grants t) (backed : Backed args w.memory) :
    ∃ task world, Scheduler.step p cfg policy tick w t = .ok (task,world) ∧
      Held policy c args grants task ∧ Confined (writes (inputs p q) args) w.memory world.memory := by
  cases current with
  | done ready => exact ⟨_,_,rfl,.done ready,.refl⟩
  | @running pc slots banks state path =>
    let a : Activation := ⟨⟨q,pc,slots⟩,[],grants,banks,[]⟩
    rcases state.step (policy := policy) backed with ⟨dst,ins,after⟩ | ⟨ok,ins,done⟩ | ⟨op,y,n,out,row,edges,ins,rule,ran,after,keep⟩
    · refine ⟨.active {a with frame := ⟨q,dst,slots⟩},w,?_,.running after (.jump path ins),.refl⟩
      simp [a,Scheduler.step,Scheduler.active,Scheduler.advanceFrame,hit ins,Machine.advance,ins,bind,Except.bind,pure,Except.pure]
    · refine ⟨.returned (.returned ok slots) grants banks,w,?_,.done ⟨done,_,path,ins⟩,.refl⟩
      simp [Scheduler.step,Scheduler.active,Scheduler.advanceFrame,hit ins,Machine.advance,ins,bind,Except.bind,pure,Except.pure]
    · obtain ⟨banks,actual⟩ := rule.runs (p := p) (cfg := cfg) (a := a) ins ran
      exact ⟨_,_,actual,.running after (.op path ins ran),keep⟩

def noGrants : Standard.Local := (([],{owned := {}}),none,none)
def plainCut : Standard.Cut := ((0,{}),.right,.right)

private theorem split : Scheduler.partition plainCut noGrants = .ok (noGrants,noGrants) := rfl
private theorem rejoin : Scheduler.rejoin plainCut noGrants noGrants = .ok noGrants := rfl

structure Arm (p : Checked) (arm : Parallel.Arm) where
  proc : CheckedProc
  found : Machine.findProc p arm.name = .ok proc
  checked : Worker p proc

/-- Map writable formals to writable caller views and ordinary captures
    to real positions in the caller frame. -/
def Arm.captures (c : Arm p arm) (caller : Proc) : Prop :=
  arm.slots.length = c.proc.decl.args.length ∧
  ∀ i : Fin arm.slots.length, arm.slots[i] < caller.slots.length ∧
    ((inputs p c.proc)[i.val]! = .bytes i.val true → (caller.slots[arm.slots[i]]!.ty == .mutbytes) = true)

instance (c : Arm p arm) (d : Proc) : Decidable (c.captures d) := by unfold Arm.captures; infer_instance

structure Certificate (p : Checked) (q : CheckedProc) (pc : Nat) where
  site : Parallel.Site
  found : Parallel.site q pc = .ok site
  left : Arm p site.left
  right : Arm p site.right
  actuals : left.captures q.decl ∧ right.captures q.decl
  cut : Capabilities.forkCut q site left.proc.decl right.proc.decl = plainCut

private def checkArm (p : Checked) (arm : Parallel.Arm) : Except Failure (Arm p arm) := do
  match found : Machine.findProc p arm.name with
  | .error why => throw ⟨arm.name,none,why⟩
  | .ok q =>
    if q.decl.isMethod || (p.methods.lookup arm.name).isSome then
      throw ⟨arm.name,none,"worker requires a concrete method selection"⟩
    return ⟨q,found,← worker p q⟩

def certify (p : Checked) (q : CheckedProc) (pc : Nat) : Except Failure (Certificate p q pc) := do
  match found : Parallel.site q pc with
  | .error why => throw ⟨q.decl.name,some pc,why⟩
  | .ok site =>
    let l ← checkArm p site.left
    let r ← checkArm p site.right
    if actuals : l.captures q.decl ∧ r.captures q.decl then
      if h : Capabilities.forkCut q site l.proc.decl r.proc.decl = plainCut then
        return ⟨site,found,l,r,actuals,h⟩
      throw ⟨q.decl.name,some pc,"dispatch partitions service grants"⟩
    throw ⟨q.decl.name,some pc,"unrepresented worker capture or writable byte permission"⟩

def gather (caller : Slots) (arm : Parallel.Arm) : Slots :=
  (arm.slots.map fun i => caller[i]!).toArray

def suspend (a : Activation) (s : Parallel.Site) : Activation :=
  {a with frame := {a.frame with slots := moveArgs a.frame.slots (s.left.slots ++ s.right.slots)}}

def joined (a : Activation) (s : Parallel.Site) (l r : Bool) (xs ys : Slots) (banks : Array System.Row) : Activation :=
  let slots := restoreArgs (restoreArgs (suspend a s).frame.slots s.left.slots xs) s.right.slots ys
  {a with frame := {a.frame with slots,pc := s.continuation l r},banks}

def Arm.writes (c : Arm p arm) (s : Slots) := Interleaving.writes (inputs p c.proc) (gather s arm)

def permitted (c : Certificate p q pc) (s : Slots) (r i : Nat) : Prop :=
  c.left.writes s r i ∨ c.right.writes s r i

/-- The input contract only concerns the state at dispatch. Read/read
    aliases need no separation. A writer can share a backing region with
    another worker as long as their accessible ranges are disjoint. -/
structure Inputs (c : Certificate p q pc) (s : Slots) (m : Memory) : Prop where
  left : Realizes (gather s c.site.left) (inputs p c.left.proc) (gather s c.site.left)
  right : Realizes (gather s c.site.right) (inputs p c.right.proc) (gather s c.site.right)
  leftFit : Backed (gather s c.site.left) m
  rightFit : Backed (gather s c.site.right) m
  leftOnly : ∀ r i, c.left.writes s r i → ¬reads (gather s c.site.right) r i
  rightOnly : ∀ r i, c.right.writes s r i → ¬reads (gather s c.site.left) r i

theorem Inputs.kept (a : Inputs c s m) (h : Confined w m n) : Inputs c s n :=
  {a with leftFit := a.leftFit.kept h, rightFit := a.rightFit.kept h}

def launches (policy : RunPolicy) (a : Activation) := policy.admitParallel || a.frame.proc.decl.body[a.frame.pc]!.totalFork

inductive Status (policy : RunPolicy) (a : Activation) (c : Certificate p a.frame.proc a.frame.pc) : Task → Prop
  | unstarted (refused : launches policy a = false) : Status policy a c (.active {a with frame := {a.frame with pc := c.site.unstarted}})
  | running (allowed : launches policy a = true) (left : Held policy c.left.checked (gather a.frame.slots c.site.left) noGrants l)
      (right : Held policy c.right.checked (gather a.frame.slots c.site.right) noGrants r) :
      Status policy a c (.joining (suspend a c.site) c.site plainCut l r)
  | done (allowed : launches policy a = true) (left : Arrived p policy c.left.proc (gather a.frame.slots c.site.left) xs l)
      (right : Arrived p policy c.right.proc (gather a.frame.slots c.site.right) ys r) :
      Status policy a c (.active (joined a c.site l r xs ys banks))

private theorem Arm.started {c : Arm p arm} (entry : Realizes args (inputs p c.proc) args) (banks : Array System.Row) :
    Held policy c.checked args noGrants (.active {frame := Machine.frame c.proc args, held := noGrants,banks}) :=
  .running ⟨_,c.checked.first,entry.enter c.checked.vacant⟩ .entry

theorem unstarted {a : Activation} (c : Certificate p a.frame.proc a.frame.pc)
    (refused : policy.admitParallel = false) (conditional : a.frame.proc.decl.body[a.frame.pc]!.totalFork = false) :
    Scheduler.step p cfg policy tick w (.active a) =
      .ok (.active {a with frame := {a.frame with pc := c.site.unstarted}},w) := by
  have gate := hit (ParallelReturn.site_calls _ _ _ c.found).2.1
  simp [Scheduler.step,Scheduler.active,gate,refused,conditional,pure,Except.pure]

theorem launch {a : Activation} (c : Certificate p a.frame.proc a.frame.pc)
    (ready : Inputs c a.frame.slots w.memory) (authority : a.held = noGrants)
    (allowed : policy.admitParallel || a.frame.proc.decl.body[a.frame.pc]!.totalFork) :
    ∃ l r n, Scheduler.step p cfg policy tick w (.active a) =
      .ok (.joining (suspend a c.site) c.site plainCut l r,n) ∧
      Held policy c.left.checked (gather a.frame.slots c.site.left) noGrants l ∧
      Held policy c.right.checked (gather a.frame.slots c.site.right) noGrants r ∧ n.memory = w.memory := by
  have gate := hit (ParallelReturn.site_calls _ _ _ c.found).2.1
  have allowed' : (!policy.admitParallel && !a.frame.proc.decl.body[a.frame.pc]!.totalFork) = false := by
    simpa [← Bool.not_or] using allowed
  simp only [Scheduler.step,Scheduler.active,gate,allowed',Bool.false_eq_true,if_false,
    c.found,c.left.found,c.right.found,Machine.frame,c.cut,suspend,authority,split,bind,Except.bind,pure,Except.pure]
  refine ⟨_,_,_,rfl,Arm.started ready.left _,Arm.started ready.right _,?_⟩
  rfl

/-- On a worker step even bytes that its sibling can only read stay
    unchanged. Both sets of descriptors retain their backing. -/
def Preserves (a : Slots) (before after : Memory) : Prop :=
  ∀ r i, reads a r i → after.regions[r]!.data[i]? = before.regions[r]!.data[i]?

inductive Update (c : Certificate p q pc) (s : Slots) (before : Memory) : Memory → Prop
  | same : Update c s before before
  | left (mine : Confined (c.left.writes s) before after)
      (theirs : Preserves (gather s c.site.right) before after) : Update c s before after
  | right (mine : Confined (c.right.writes s) before after)
      (theirs : Preserves (gather s c.site.left) before after) : Update c s before after

theorem Update.confined (change : Update c s before after) : Confined (permitted c s) before after := by
  cases change with
  | same => exact .refl
  | left mine _ => exact mine.weaken (fun _ _ => Or.inl)
  | right mine _ => exact mine.weaken (fun _ _ => Or.inr)

def Progress (policy : RunPolicy) (a : Activation) (c : Certificate p a.frame.proc a.frame.pc)
    (w : World) (out : Result (Task × World)) :=
  ∃ t n, out = .ok (t,n) ∧ Status policy a c t ∧ Update c a.frame.slots w.memory n.memory

/-- Any next scheduler choice is safe while either child runs. A returned
    sibling retains its own frame and its read permission until both return. -/
theorem one {a : Activation} {c : Certificate p a.frame.proc a.frame.pc}
    (ready : Inputs c a.frame.slots w.memory) (authority : a.held = noGrants)
    (allowed : launches policy a = true)
    (left : Held policy c.left.checked (gather a.frame.slots c.site.left) noGrants l)
    (right : Held policy c.right.checked (gather a.frame.slots c.site.right) noGrants r) :
    Progress policy a c w (Scheduler.step p cfg policy tick w (.joining (suspend a c.site) c.site plainCut l r)) := by
  let pair := Task.joining (suspend a c.site) c.site plainCut
  let advance := Scheduler.step p cfg policy (tick/2) w
  have goLeft : Progress policy a c w (do let (t,n) ← advance l; pure (pair t r,n)) := by
    obtain ⟨t,n,stepped,after,keep⟩ := left.step (policy := policy) (cfg := cfg) (tick := tick/2) ready.leftFit
    have other : Preserves (gather a.frame.slots c.site.right) w.memory n.memory :=
      fun i j hit => keep.outside i j (fun mine => ready.leftOnly i j mine hit)
    exact ⟨pair t r,n,by simp [advance,stepped,bind,Except.bind,pure,Except.pure],.running allowed after right,.left keep other⟩
  have goRight : Progress policy a c w (do let (t,n) ← advance r; pure (pair l t,n)) := by
    obtain ⟨t,n,stepped,after,keep⟩ := right.step (policy := policy) (cfg := cfg) (tick := tick/2) ready.rightFit
    have other : Preserves (gather a.frame.slots c.site.left) w.memory n.memory :=
      fun i j hit => keep.outside i j (fun mine => ready.rightOnly i j mine hit)
    exact ⟨pair l t,n,by simp [advance,stepped,bind,Except.bind,pure,Except.pure],.running allowed left after,.right keep other⟩
  cases left <;> cases right
  case running.running =>
    rw [Scheduler.step] <;> try {intros; contradiction}
    split <;> first | exact goLeft | exact goRight
  case running.done => exact goLeft
  case done.running => exact goRight
  case done.done _ _ _ left _ _ _ right =>
    rw [Scheduler.step]
    simp only [rejoin,bind,Except.bind,pure,Except.pure]
    refine ⟨_,w,rfl,?_,.same⟩
    rw [← authority]
    exact .done allowed left right

/-- Follow an arbitrary finite list of scheduler choices until this caller
    resumes. Worker loops need not finish. -/
def untilJoin (p : Checked) (cfg : Runtime.Service.RunOptions) (policy : RunPolicy) :
    Task → World → List Nat → Result (Task × World)
  | t@(.joining ..), w, tick :: ticks => do
    let (next,world) ← Scheduler.step p cfg policy tick w t
    untilJoin p cfg policy next world ticks
  | t,w,_ => pure (t,w)

private theorem follow {a : Activation} {c : Certificate p a.frame.proc a.frame.pc}
    (ready : Inputs c a.frame.slots w.memory) (authority : a.held = noGrants) (now : Status policy a c t) :
    ∃ next n, untilJoin p cfg policy t w ticks = .ok (next,n) ∧ Status policy a c next ∧
      Confined (permitted c a.frame.slots) w.memory n.memory := by
  induction ticks generalizing t w with
  | nil => exact ⟨t,w,by cases t <;> rfl,now,.refl⟩
  | cons tick rest ih =>
    cases now with
    | done allowed left right => exact ⟨_,w,rfl,.done allowed left right,.refl⟩
    | unstarted denied => exact ⟨_,w,rfl,.unstarted denied,.refl⟩
    | running allowed left right =>
      obtain ⟨child,v,ran,live,update⟩ := one (cfg := cfg) (policy := policy) (tick := tick) ready authority allowed left right
      obtain ⟨last,n,done,final,keep⟩ := ih (ready.kept update.confined) live
      exact ⟨last,n,by simpa [untilJoin,ran,bind,Except.bind] using done,final,update.confined.trans keep⟩

/-- Prefix safety for the actual Reference scheduler, including an unstarted
    launch, an arbitrary pause with running or returned children, and all
    four combinations of joined returns. -/
theorem prefixes {a : Activation} (c : Certificate p a.frame.proc a.frame.pc)
    (ready : Inputs c a.frame.slots w.memory) (authority : a.held = noGrants) (ticks : List Nat) :
    ∃ next n, (Scheduler.step p cfg policy tick w (.active a) >>= fun (child,m) =>
      untilJoin p cfg policy child m ticks) = .ok (next,n) ∧ Status policy a c next ∧
      Inputs c a.frame.slots n.memory ∧ Confined (permitted c a.frame.slots) w.memory n.memory := by
  by_cases allow : (policy.admitParallel || a.frame.proc.decl.body[a.frame.pc]!.totalFork) = true
  · obtain ⟨l,r,v,start,left,right,memory⟩ := launch (cfg := cfg) (tick := tick) c ready authority allow
    have held : Inputs c a.frame.slots v.memory := memory.symm ▸ ready
    obtain ⟨last,n,ran,st,keep⟩ := follow (cfg := cfg) (policy := policy) (ticks := ticks) held authority (.running allow left right)
    rw [memory] at keep
    exact ⟨last,n,by simpa [start,bind,Except.bind] using ran,st,ready.kept keep,keep⟩
  · have denied : launches policy a = false := Bool.eq_false_iff.mpr allow
    simp only [Bool.or_eq_true,not_or,Bool.not_eq_true] at allow
    rw [unstarted c allow.1 allow.2]
    exact ⟨_,w,by cases ticks <;> rfl,.unstarted denied,ready,.refl⟩

end Vive.Core.Reference.Interleaving
