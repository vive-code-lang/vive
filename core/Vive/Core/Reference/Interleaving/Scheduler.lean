-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Interleaving.Progress

namespace Vive.Core.Reference.Interleaving
open scoped Vive.Core.Result
open Scheduler (Activation World Task)

structure Arm (p : Checked) (arm : Parallel.Arm) where
  proc : CheckedProc
  found : Machine.findProc p arm.name = .ok proc
  checked : Worker p proc

/-- Map writable formals to writable caller views and ordinary captures
    to real positions in the caller frame. -/
def Arm.captures (c : Arm p arm) (caller : Proc) : Prop :=
  arm.slots.length = c.proc.decl.args.length ∧
  ∀ i : Fin arm.slots.length, arm.slots[i] < caller.slots.length ∧
    (Hosted.editable c.proc.decl i.val → Hosted.editable caller arm.slots[i])

instance (c : Arm p arm) (d : Proc) : Decidable (c.captures d) := by
  let bound := d.args.length + d.locals.length
  have size : d.slots.length = bound := List.length_append
  unfold Arm.captures
  simp only [size,Decidable.imp_iff_not_or]
  infer_instance

structure Certificate (p : Checked) (q : CheckedProc) (pc : Nat) where
  site : Parallel.Site
  found : Parallel.site q pc = .ok site
  left : Arm p site.left
  right : Arm p site.right
  actuals : left.captures q.decl ∧ right.captures q.decl
  cut : Capabilities.forkCut q site left.proc.decl right.proc.decl = plainCut

/-- A worker's body is independent of the caller slots. Keep the
    procedure lookup proof with it and check the captures at every gate. -/
abbrev WorkerCache (p : Checked) := Std.DHashMap String fun name =>
  (q : {q // Machine.findProc p name = .ok q}) × Worker p q.val

def Arm.remember (c : Arm p a) (done : WorkerCache p) : WorkerCache p :=
  done.insertIfNew a.name ⟨⟨c.proc,c.found⟩,c.checked⟩

private def checkArm (done : WorkerCache p) (arm : Parallel.Arm) : Except Failure (Arm p arm) := do
  match found : Machine.findProc p arm.name with
  | .error why => throw ⟨arm.name,none,why⟩
  | .ok q =>
    if q.decl.isMethod || (p.methods.lookup arm.name).isSome then
      throw ⟨arm.name,none,"worker requires a concrete method selection"⟩
    if let some ⟨⟨proc,hit⟩,plan⟩ := done.get? arm.name then return ⟨proc,hit,plan⟩
    return ⟨q,found,← worker p q⟩

def WorkerCache.gate (done : WorkerCache p) (q : CheckedProc) (pc : Nat) : Except Failure (Certificate p q pc) := do
  match found : Parallel.site q pc with
  | .error why => throw ⟨q.decl.name,some pc,why⟩
  | .ok site =>
    let l ← checkArm done site.left
    let r : Arm p site.right ←
      if same : site.left.name = site.right.name then pure ⟨l.proc,same ▸ l.found,l.checked⟩
      else checkArm done site.right
    if actuals : l.captures q.decl ∧ r.captures q.decl then
      if h : Capabilities.forkCut q site l.proc.decl r.proc.decl = plainCut then
        return ⟨site,found,l,r,actuals,h⟩
      throw ⟨q.decl.name,some pc,"dispatch partitions service grants"⟩
    throw ⟨q.decl.name,some pc,"unrepresented worker capture or writable byte permission"⟩

def certify (p : Checked) (q : CheckedProc) (pc : Nat) : Except Failure (Certificate p q pc) :=
  WorkerCache.gate {} q pc

def Arm.widths (c : Arm p arm) := Interleaving.widths (inputs p c.proc)

def Arm.writes (c : Arm p arm) (s : Slots) := Interleaving.writes (inputs p c.proc) (gather s arm)

def permitted (c : Certificate p q pc) (s : Slots) (r : ByteRegion) (i : Nat) : Prop :=
  c.left.writes s r i ∨ c.right.writes s r i

/-- The input contract only concerns the state at dispatch. Read/read
    aliases need no separation. A writer can share a backing region with
    another worker as long as their accessible ranges are disjoint. -/
structure Inputs (c : Certificate p q pc) (s : Slots) (m : Memory) : Prop where
  left : Realizes (gather s c.site.left) (inputs p c.left.proc) (gather s c.site.left)
  right : Realizes (gather s c.site.right) (inputs p c.right.proc) (gather s c.site.right)
  leftFit : Backed c.left.widths (gather s c.site.left) m
  rightFit : Backed c.right.widths (gather s c.site.right) m
  leftApart : Separated c.left.widths (inputs p c.left.proc) (gather s c.site.left)
  rightApart : Separated c.right.widths (inputs p c.right.proc) (gather s c.site.right)
  leftOnly : ∀ r i, c.left.writes s r i → ¬reads c.right.widths (gather s c.site.right) r i
  rightOnly : ∀ r i, c.right.writes s r i → ¬reads c.left.widths (gather s c.site.left) r i

theorem Inputs.kept (a : Inputs c s m) (h : Confined w m n) : Inputs c s n :=
  {a with leftFit := a.leftFit.kept h, rightFit := a.rightFit.kept h}

inductive Status (policy : RunPolicy) (a : Activation) (c : Certificate p a.frame.proc a.frame.pc) : Task → Prop
  | unstarted (refused : launches policy a = false) : Status policy a c (.active {a with frame := {a.frame with pc := c.site.unstarted}})
  | running (allowed : launches policy a = true) (left : Held policy c.left.checked (gather a.frame.slots c.site.left) l)
      (right : Held policy c.right.checked (gather a.frame.slots c.site.right) r) :
      Status policy a c (.joining (suspend a c.site) c.site plainCut l r)
  | done (allowed : launches policy a = true) (left : Arrived p policy c.left.proc (gather a.frame.slots c.site.left) xs l)
      (right : Arrived p policy c.right.proc (gather a.frame.slots c.site.right) ys r) :
      Status policy a c (.active (joined a c.site l r xs ys banks))

private theorem Arm.started {c : Arm p arm} (entry : Realizes args (inputs p c.proc) args) (banks : Array System.Row) :
    Held policy c.checked args (.active {frame := Machine.frame c.proc args, held := noGrants,banks}) :=
  .running (.here c.checked.first (.root rfl) (entry.enter (c.checked.ready c.checked.first rfl)) .entry)

theorem unstarted {a : Activation} (c : Certificate p a.frame.proc a.frame.pc)
    (refused : policy.admitParallel = false) (conditional : a.frame.proc.decl.body[a.frame.pc]!.totalFork = false) :
    Scheduler.step p cfg policy tick w (.active a) =
      .ok (.active {a with frame := {a.frame with pc := c.site.unstarted}},w) := by
  have gate := hit (ParallelReturn.site_calls _ _ _ c.found).2.1
  exact LaunchStep.runs (cfg := cfg) gate (.denied (Bool.or_eq_false_iff.mpr ⟨refused,conditional⟩))

theorem launch {a : Activation} (c : Certificate p a.frame.proc a.frame.pc)
    (ready : Inputs c a.frame.slots w.memory) (authority : a.held = noGrants)
    (allowed : policy.admitParallel || a.frame.proc.decl.body[a.frame.pc]!.totalFork) :
    ∃ l r n, Scheduler.step p cfg policy tick w (.active a) =
      .ok (.joining (suspend a c.site) c.site plainCut l r,n) ∧
      Held policy c.left.checked (gather a.frame.slots c.site.left) l ∧
      Held policy c.right.checked (gather a.frame.slots c.site.right) r ∧ n.memory = w.memory := by
  obtain ⟨_,_,_,ran,same⟩ := launchAt (cfg := cfg) (tick := tick) (w := w)
    c.found c.left.found c.right.found c.cut authority allowed
  exact ⟨_,_,_,ran,Arm.started ready.left _,Arm.started ready.right _,same⟩

/-- On a worker step even bytes that its sibling can only read stay
    unchanged. Both sets of descriptors retain their backing. -/
def Preserves (sizes : Widths) (a : Slots) (before after : Memory) : Prop :=
  ∀ r i, reads sizes a r i → after.regions[r]!.data[i]? = before.regions[r]!.data[i]?

inductive Update (c : Certificate p q pc) (s : Slots) (before : Memory) : Memory → Prop
  | same : Update c s before before
  | left (mine : Confined (c.left.writes s) before after)
      (theirs : Preserves c.right.widths (gather s c.site.right) before after) : Update c s before after
  | right (mine : Confined (c.right.writes s) before after)
      (theirs : Preserves c.left.widths (gather s c.site.left) before after) : Update c s before after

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
    (left : Held policy c.left.checked (gather a.frame.slots c.site.left) l)
    (right : Held policy c.right.checked (gather a.frame.slots c.site.right) r) :
    Progress policy a c w (Scheduler.step p cfg policy tick w (.joining (suspend a c.site) c.site plainCut l r)) := by
  let pair := Task.joining (suspend a c.site) c.site plainCut
  let advance := Scheduler.step p cfg policy (tick/2) w
  have goLeft : Progress policy a c w (do let (t,n) ← advance l; pure (pair t r,n)) := by
    obtain ⟨t,n,stepped,after,keep,access⟩ := left.step (policy := policy) (cfg := cfg) (tick := tick/2) ready.leftApart
    have other : Preserves c.right.widths (gather a.frame.slots c.site.right) w.memory n.memory :=
      fun i j hit => keep.outside i j (fun mine => ready.leftOnly i j mine hit)
    exact ⟨pair t r,n,by simp [advance,stepped],.running allowed after right,.left keep other⟩
  have goRight : Progress policy a c w (do let (t,n) ← advance r; pure (pair l t,n)) := by
    obtain ⟨t,n,stepped,after,keep,access⟩ := right.step (policy := policy) (cfg := cfg) (tick := tick/2) ready.rightApart
    have other : Preserves c.left.widths (gather a.frame.slots c.site.left) w.memory n.memory :=
      fun i j hit => keep.outside i j (fun mine => ready.rightOnly i j mine hit)
    exact ⟨pair l t,n,by simp [advance,stepped],.running allowed left after,.right keep other⟩
  have choice := choose (p := p) (cfg := cfg) (policy := policy) (tick := tick) (w := w)
    (fork := c.site) authority left.ordinary right.ordinary
  generalize Scheduler.step p cfg policy tick w _ = result at choice ⊢
  cases choice with
  | runLeft => exact goLeft
  | runRight => exact goRight
  | done hl hr =>
    subst l; subst r
    exact ⟨_,w,rfl,.done allowed (Held.arrived left) (Held.arrived right),.same⟩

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
