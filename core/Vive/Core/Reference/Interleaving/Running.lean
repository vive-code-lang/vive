-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Interleaving.Worker
import Vive.Core.Reference.Scheduler
import Vive.Core.Reference.ParallelReturn

namespace Vive.Core.Reference.Interleaving
open Scheduler (Activation World Task)

theorem hit {q : CheckedProc} {pc : Nat} {ins : Instr} (site : q.code[pc]? = some ins) : q.code[pc]! = ins := by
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

theorem split : Scheduler.partition plainCut noGrants = .ok (noGrants,noGrants) := rfl
theorem rejoin : Scheduler.rejoin plainCut noGrants noGrants = .ok noGrants := rfl

/-- The symbolic and physical stacks share continuations. Each saved
    frame holds only unpassed slots. Its history pauses at the call. -/
inductive Frames (p : Checked) (q : CheckedProc) (policy : RunPolicy) (args : Slots) :
    Option String → CheckedProc → Slots → List Parked → List Machine.Continuation → List Scheduler.Saved → Prop
  | root : Frames p q policy args none q (entrySlots q args) [] [] []
  | call (rest : Frames p q policy args parentName caller start parked stack saved)
      (history : History p policy caller start atPC slots) (state : Realizes args row slots)
      (site : caller.code[atPC]? = some (.step (.call name ts xs []) y n))
      (found : Machine.findProc p name = .ok callee) :
      Frames p q policy args (some name) callee (entrySlots callee ((xs.map fun i => slots[i]!).toArray))
        (⟨parentName,row,xs,y,n⟩ :: parked)
        (⟨⟨caller,atPC,moveArgs slots xs⟩,xs,[],y,n⟩ :: stack)
        (⟨plainCut,noGrants,banks,xs,tail⟩ :: saved)

private theorem Frames.found (state : Frames p q policy args name current start parked stack saved) :
    resolve p q name = .ok current := by
  cases state with
  | root => rfl
  | call _ _ _ _ found => exact found

def heldSlots (current : Slots) : List Machine.Continuation → Slots
  | [] => current
  | parent :: rest => current ++ heldSlots parent.caller.slots rest

theorem Frames.actual (state : Frames p q policy args name current start parked stack saved)
    (active : Realizes args row slots) : Realizes args (inventory row parked) (heldSlots slots stack) := by
  induction state generalizing row slots with
  | root => exact active
  | call _ _ previous _ _ ih => exact active.append (ih (previous.vacate _))

/-- A returned worker keeps its outputs until join. A running worker
    holds its entire capture inventory across active and saved frames. -/
inductive Held (policy : RunPolicy) (c : Worker p q) (args : Slots) : Task → Prop where
  | running (visited : (⟨name,pc,row,parked⟩ : Point) ∈ c.points)
      (stack : Frames p q policy args name current start parked ks ss)
      (state : Realizes args row slots) (path : History p policy current start pc slots) :
      Held policy c args (.active ⟨⟨current,pc,slots⟩,ks,noGrants,banks,ss⟩)
  | done (state : Arrived p policy q args slots ok) :
      Held policy c args (.returned (.returned ok slots) noGrants banks)

theorem Held.inventory {c : Worker p q} (held : Held policy c args task) :
    ∃ slots, Inventory p q args slots ∧
      ((∃ a, task = .active a ∧ heldSlots a.frame.slots a.stack = slots) ∨
       (∃ ok banks, task = .returned (.returned ok slots) noGrants banks)) := by
  cases held with
  | running member frames state _ =>
    obtain ⟨_,found,_⟩ := c.closed _ member
    exact ⟨_,⟨_,frames.actual state,found.conserved⟩,.inl ⟨_,rfl,rfl⟩⟩
  | done arrived =>
    obtain ⟨row,actual,kept,_⟩ := arrived.finished
    exact ⟨_,⟨row,actual,kept⟩,.inr ⟨_,_,rfl⟩⟩

theorem enterCall (site : q.code[pc]? = some (.step (.call name ts xs ws) y n))
    (prepared : prepareCall slots xs ws = .ok (some (args,parents)))
    (found : Machine.findProc p name = .ok f) (plain : f.decl.nativeLeaf.isSome = false)
    (cut : Capabilities.callCut q pc f.decl = plainCut) :
    ∃ bs v, Scheduler.active p cfg policy ⟨⟨q,pc,slots⟩,stack,noGrants,banks,saved⟩ w =
      .ok (.active ⟨Machine.frame f args,
        ⟨⟨q,pc,moveArgs slots xs⟩,xs,parents,y,n⟩ :: stack,noGrants,bs,
        ⟨plainCut,noGrants,banks,xs,q.decl.body[pc]!.tailCall⟩ :: saved⟩,v) ∧ v.memory = w.memory := by
  simp [Scheduler.active,Scheduler.advanceFrame,hit site,Machine.advance,site,prepared,found,plain,
    Machine.frame,cut,split,bind,Except.bind,pure,Except.pure]
  exact ⟨_,_,⟨rfl,rfl⟩,rfl⟩

theorem refusedWindow (refused : prepareCall slots xs ws = .ok none) : (!ws.isEmpty) = true := by
  cases ws <;> first | rfl | rw [prepare_empty] at refused; cases refused

theorem rejectedCall (site : q.code[pc]? = some (.step (.call name ts xs ws) y n))
    (refused : prepareCall slots xs ws = .ok none) :
    Scheduler.active p cfg policy ⟨⟨q,pc,slots⟩,stack,noGrants,banks,saved⟩ w =
      .ok (.active ⟨⟨q,n,slots⟩,stack,noGrants,banks,saved⟩,w) := by
  have nonempty : ws.isEmpty = false := by simpa using refusedWindow refused
  simp [Scheduler.active,Scheduler.advanceFrame,hit site,Machine.advance,site,refused,nonempty,bind,Except.bind,pure,Except.pure]

private theorem ordinaryReturn (site : q.code[pc]? = some (.ret ok)) :
    ∃ bs, Scheduler.active p cfg policy ⟨⟨q,pc,slots⟩,⟨⟨parent,i,parked⟩,xs,[],y,n⟩ :: stack,
      noGrants,banks,⟨plainCut,noGrants,ret,xs,tail⟩ :: saved⟩ w =
      .ok (.active ⟨⟨parent,if ok then y else n,restoreArgs parked xs slots⟩,stack,noGrants,bs,saved⟩,w) := by
  cases tail <;> simp [Scheduler.active,Scheduler.advanceFrame,hit site,Machine.advance,site,restoreParents,
    rejoin,bind,Except.bind,pure,Except.pure]

theorem procedure (found : Machine.findProc p name = .ok f) :
    p.procs.find? (·.decl.name == name) = some f := by
  unfold Machine.findProc at found
  split at found <;> rename_i eq <;> cases found
  rwa [Checked.findProc?_eq] at eq

theorem Held.step {c : Worker p q} (now : Held policy c args t) (backed : Backed args w.memory) :
    ∃ task world, Scheduler.step p cfg policy tick w t = .ok (task,world) ∧
      Held policy c args task ∧ Confined (writes (inputs p q) args) w.memory world.memory := by
  cases now with
  | done ready => exact ⟨_,_,rfl,.done ready,.refl⟩
  | @running name pc row parked current start ks ss slots banks seen frames live path =>
    let a : Activation := ⟨⟨current,pc,slots⟩,ks,noGrants,banks,ss⟩
    obtain ⟨xs,⟨kept,f,ins,loc,atPC,action⟩,closed⟩ := c.closed _ seen
    cases Except.ok.inj (loc.symm.trans frames.found)
    dsimp only at atPC
    cases action with
    | @jump dst =>
      refine ⟨.active {a with frame := ⟨current,dst,slots⟩},w,?_,
        .running (closed _ List.mem_cons_self) frames live (.jump path atPC),.refl⟩
      simp [a,Scheduler.step,Scheduler.active,Scheduler.advanceFrame,hit atPC,Machine.advance,atPC,bind,Except.bind,pure,Except.pure]
    | step rule =>
      obtain ⟨out,next,ran,edge,actual,keep⟩ := rule.sound (policy := policy) live backed
      obtain ⟨_,did⟩ := rule.runs (p := p) (cfg := cfg) (a := a) atPC ran
      have entered := closed _ (List.mem_map.mpr ⟨_,edge,rfl⟩)
      exact ⟨_,_,did,.running entered frames actual (.op path atPC ran),keep⟩
    | call found plain vacant cut =>
      obtain ⟨bs,v,did,unchanged⟩ := enterCall (cfg := cfg) (policy := policy) (w := w)
        (slots := slots) (stack := ks) (banks := banks) (saved := ss) atPC (prepare_empty _ _) found plain cut
      exact ⟨_,v,did,.running (closed _ List.mem_cons_self) (.call frames path live atPC found)
        ((live.pick _).enter vacant) .entry,unchanged.symm ▸ Confined.refl⟩
    | finish empty result =>
      cases frames <;> try contradiction
      refine ⟨.returned (.returned _ slots) noGrants banks,w,?_,.done ⟨⟨row,live,kept,result⟩,_,path,atPC⟩,.refl⟩
      simp [Scheduler.step,Scheduler.active,Scheduler.advanceFrame,hit atPC,Machine.advance,atPC,bind,Except.bind,pure,Except.pure]
    | returned pending result =>
      cases frames with
      | root => contradiction
      | @call _ parent _ _ stack saved old here prior _ _ actuals y n callee original tail rest hist before called found =>
        cases pending
        obtain ⟨bs,did⟩ := ordinaryReturn (p := p) (cfg := cfg) (policy := policy) (w := w) (slots := slots)
          (parent := parent) (parked := moveArgs here actuals) (i := old) (xs := actuals) (y := y) (n := n)
          (stack := stack) (banks := banks) (ret := original) (tail := tail) (saved := saved) atPC
        have resumed := History.call hist called (prepare_empty here actuals) (procedure found) path atPC
        exact ⟨_,w,did,.running (closed _ List.mem_cons_self) rest
          ((before.vacate actuals).install actuals live) resumed,.refl⟩

end Vive.Core.Reference.Interleaving
