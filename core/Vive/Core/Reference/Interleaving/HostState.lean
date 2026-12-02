-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Interleaving.HostLoans

namespace Vive.Core.Reference.Interleaving.Hosted
open Scheduler (Activation Task World)
open FrameOccupancy

/-- Select a live activation by left/right choices through nested joins. -/
def focus : List Bool → Task → Option Activation
  | [],.active a => some a
  | false :: path,.joining _ _ _ l _ => focus path l
  | true :: path,.joining _ _ _ _ r => focus path r
  | _,_ => none

def Returned (p : Checked) (policy : RunPolicy) (q : CheckedProc) (args slots : Slots) (ok : Bool) :=
  ∃ pc, Path p policy q (entrySlots q args) pc slots ∧ q.code[pc]? = some (.ret ok)

private theorem Returned.replay {arm : Parallel.Arm} (h : Returned p policy f (gather s arm) out ok)
    (found : Machine.findProc p arm.name = .ok f) : Replays q (Path p policy q start) arm s out ok := by
  intro _ _ _ _ _ site prior same
  rw [← same] at h
  obtain ⟨_,ran,stop⟩ := h
  exact .call prior site (prepare_empty _ _) (procedure found) ran stop

theorem rejoined (site : Parallel.site q pc = .ok fork)
    (past : Path p policy q start pc s)
    (lf : Machine.findProc p fork.left.name = .ok lp) (rf : Machine.findProc p fork.right.name = .ok rp)
    (left : Returned p policy lp (gather s fork.left) xs l)
    (right : Returned p policy rp (gather s fork.right) ys r) :
    Path p policy q start (fork.continuation l r)
      (restoreArgs (restoreArgs (moveArgs s (fork.left.slots ++ fork.right.slots)) fork.left.slots xs) fork.right.slots ys) := by
  refine replayJoin site ?_ (left.replay lf) (right.replay rf)
  intro _ _ gate
  exact .scheduled past gate .gate

def allowProviders
    (c : Composition.Certificate source graph root) :
    Composition.Certificate source graph root true :=
  ⟨c.names,c.root,by
    intro name member
    rcases c.bodies name member with ready | ⟨bad,_⟩
    · exact .inl ready
    · cases bad⟩

structure Began (source : Program) (p : Checked) (names : List String) (q : CheckedProc) (args : Slots) : Prop where
  body : ∃ name ∈ names, p.findProc? name = some q ∧ Nonempty (Composition.Certificate source p name true)
  ordinary : q.decl.nativeLeaf.isSome = false
  valid : Composition.Inputs p.records q.decl args

theorem Began.registered (input : Began source p names q args) : Registered p names q := by
  obtain ⟨_,member,site,_⟩ := input.body
  exact ⟨_,member,site⟩

theorem Began.current (input : Began source p names q args) (control : Control p names mode)
    (here : Current p policy q args f stack) : Admitted p names f.proc mode ∧ f.pc < f.proc.code.size := by
  obtain ⟨_,saved,path⟩ := here
  have body := control.body (stays control input.registered saved)
  exact ⟨body,currentPC body (plain input.ordinary saved) path⟩

theorem Began.prepare (input : Began source p names q args) (here : Current p policy q args f stack)
    (site : f.proc.code[f.pc]? = some (.step (.call name ts xs ws) y n))
    (target : Machine.findProc p name = .ok child)
    (prepared : prepareCall f.slots xs ws = .ok (some (actual,parents))) :
    Composition.Inputs p.records child.decl actual := by
  obtain ⟨_,_,resolved,⟨proof⟩⟩ := input.body
  exact proof.prepare resolved input.valid here.typed site target prepared

theorem Began.dispatch (input : Began source p names q args) (control : Control p names mode)
    (here : Current p policy q args f stack) (site : Parallel.site f.proc f.pc = .ok gate)
    (lf : Machine.findProc p gate.left.name = .ok left) (rf : Machine.findProc p gate.right.name = .ok right) :
    Began source p names left (gather f.slots gate.left) ∧ Began source p names right (gather f.slots gate.right) := by
  obtain ⟨_,_,resolved,⟨proof⟩⟩ := input.body
  obtain ⟨ls,rs,lc,rc,lplain,rplain⟩ := proof.dispatch resolved input.valid here.typed site lf rf
  have body := (input.current control here).1
  obtain ⟨_,_,⟨_,l⟩,⟨_,r,_⟩⟩ := ParallelReturn.site_calls _ _ _ site
  exact ⟨⟨⟨_,(body.calls l (found lf)).1,found lf,lc⟩,lplain,ls⟩,
    ⟨⟨_,(body.calls r (found rf)).1,found rf,rc⟩,rplain,rs⟩⟩

theorem Began.exit (input : Began source p names q args) (ret : Returned p policy q args slots ok) :
    Composition.Outputs p.records q.decl args ok slots := by
  obtain ⟨_,_,resolved,⟨proof⟩⟩ := input.body
  obtain ⟨_,path,site⟩ := ret
  exact Composition.suppliedReturn proof resolved input.valid path.typed site

/-- Before either worker returns, both have already received their
    typed arguments. The waiting caller retains its own full history. -/
inductive Forest (source : Program) (p : Checked) (names : List String) (policy : RunPolicy) :
    CheckedProc → Slots → Task → Prop
  | active (input : Began source p names q args) (current : Current p policy q args a.frame a.stack) :
      Forest source p names policy q args (.active a)
  | done (input : Began source p names q args) (exit : Returned p policy q args slots ok) :
      Forest source p names policy q args (.returned (.returned ok slots) held banks)
  | joining (input : Began source p names q args) (current : Current p policy q args a.frame a.stack)
      (site : Parallel.site a.frame.proc a.frame.pc = .ok fork) (launch : launches policy a = true)
      (lf : Machine.findProc p fork.left.name = .ok lp) (rf : Machine.findProc p fork.right.name = .ok rp)
      (left : Forest source p names policy lp (gather a.frame.slots fork.left) l)
      (right : Forest source p names policy rp (gather a.frame.slots fork.right) r) :
      Forest source p names policy q args (.joining (suspend a fork) fork cut l r)

theorem Forest.returned (live : Forest source p names policy q args (.returned stop held banks)) :
    ∃ ok slots, stop = .returned ok slots ∧ Composition.Outputs p.records q.decl args ok slots := by
  cases live with
  | done input exit => exact ⟨_,_,rfl,input.exit exit⟩

def Typed (source : Program) (p : Checked) (f : Machine.Frame) :=
  f.slots.size = f.proc.decl.slots.length ∧ ∃ rows,
    Check.flowStates source f.proc.decl f.proc.code p.withoutErr (CallFrame.infer p) = .ok rows ∧
    FrameOccupancy.Realizes (Composition.state rows f.pc) f.slots ∧
    ∃ values, Composition.Matches p.records values (Composition.factsAt p.records f.proc.decl rows f.pc) f.slots

def Parked (source : Program) (p : Checked) (caller : Machine.Frame) (passed : List Nat) :=
  ∃ full, Typed source p {caller with slots := full} ∧
    caller.slots.size = full.size ∧ ∀ i : Nat, caller.slots[i]! = if i ∈ passed then none else full[i]!

theorem Typed.park {f : Machine.Frame} (h : Typed source p f) (xs : List Nat) :
    Parked source p {f with slots := moveArgs f.slots xs} xs := by
  refine ⟨f.slots,h,moveArgs_size _ _,fun i => ?_⟩
  simpa only [CallInventory.value_eq_join] using CallCustody.saved_slot f.slots xs i

def Suspended (source : Program) (p : Checked) (ks : List Machine.Continuation) :=
  ∀ k ∈ ks, Parked source p k.caller k.args

private theorem Began.saved (inputs : Began source p names q args)
    (saved : Provider.SavedPath p policy (Supply p) q (entrySlots q args) proc start stack) :
    start.size = proc.decl.slots.length ∧ Suspended source p stack := by
  obtain ⟨_,_,resolved,⟨proof⟩⟩ := inputs.body
  induction saved with
  | root => exact ⟨by simp [entrySlots,Proc.slots,inputs.valid.arity],by simp [Suspended]⟩
  | @push proc first stack pc slots name ts xs ws y n actual parents callee prior path site prepared found _ ih =>
    let caller := Machine.Frame.mk proc pc slots
    have here : Current p policy q args caller stack := ⟨_,prior,path⟩
    have formals : Machine.findProc p name = .ok callee := by simp [Machine.findProc,found]
    have input := inputs.prepare here site formals prepared
    have now : Typed source p caller :=
      ⟨(Provider.History.frame_size path).trans ih.1,Composition.suppliedCurrent proof resolved inputs.valid here.typed⟩
    refine ⟨by simp [entrySlots,Proc.slots,input.arity],fun k member => ?_⟩
    rcases List.mem_cons.mp member with rfl|member
    · exact now.park xs
    · exact ih.2 k member

theorem Began.frame (inputs : Began source p names q args) (now : Current p policy q args f ks) :
    Typed source p f ∧ Suspended source p ks := by
  obtain ⟨_,_,hit,⟨proof⟩⟩ := inputs.body
  have checked := now.typed
  obtain ⟨_,saved,path⟩ := now
  obtain ⟨size,earlier⟩ := inputs.saved saved
  exact ⟨⟨(Provider.History.frame_size path).trans size,Composition.suppliedCurrent proof hit inputs.valid checked⟩,earlier⟩

/-- All live frames match their flow row. Suspended frames match the
    pre-transfer row with exactly the delegated slots vacated. Completed
    workers hold the full typed results of their selected exit. -/
inductive Inventory (source : Program) (p : Checked) : CheckedProc → Slots → Task → Prop
  | active (now : Typed source p a.frame) (saved : Suspended source p a.stack) :
      Inventory source p q args (.active a)
  | done (ret : Composition.Outputs p.records q.decl args ok slots) :
      Inventory source p q args (.returned (.returned ok slots) held banks)
  | joining (caller : Parked source p (suspend a fork).frame (fork.left.slots ++ fork.right.slots))
      (saved : Suspended source p a.stack)
      (left : Inventory source p lp (gather a.frame.slots fork.left) l)
      (right : Inventory source p rp (gather a.frame.slots fork.right) r) :
      Inventory source p q args (.joining (suspend a fork) fork cut l r)

theorem Forest.inventory (live : Forest source p names policy q args t) : Inventory source p q args t := by
  induction live with
  | active input state => obtain ⟨f,ks⟩ := input.frame state; exact .active f ks
  | done input exit => exact .done (input.exit exit)
  | joining input before _ _ _ _ _ _ left right =>
    obtain ⟨f,ks⟩ := input.frame before
    exact .joining (f.park _) ks left right

/-- A worker's incoming memory-view descriptors survive every call,
    narrowed window, provider response and rejoin on its history. -/
theorem Forest.descriptor (live : Forest source p names policy q args (.returned (.returned tag slots) held banks))
    (safe : Control p names mode) (known : views p names) (i : Fin q.decl.args.length)
    (incoming : Schedule.descriptor q i.val) : slots[i.val]? = args[i.val]? := by
  cases live with | done input exit =>
    obtain ⟨_,path,_⟩ := exit
    have bound : i.val < args.size := input.valid.arity.symm ▸ i.isLt
    rw [path.descriptor safe known input.registered incoming,entrySlots,Array.getElem?_append_left bound]

end Vive.Core.Reference.Interleaving.Hosted
