-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.InstructionStep
import Vive.Core.Native.MappedC.Bodies.Group
import ViveProofs.ABI.Mapped.Bodies.Local
import ViveProofs.ABI.Mapped.Bodies.Retention
import ViveProofs.ABI.Mapped.Bodies.Wrapped
import ViveProofs.ABI.Mapped.Bodies.Calls

/-! Suspended calls carry the original caller's representation and
the verified routes on both returns. No bound on call depth enters
the relation. -/
namespace ViveProofs.ABI.Mapped.Bodies
open Vive.Core Native.MappedC Native.MappedC.Bodies Reference Reference.Machine
open Vive.C.Mapped
open Body (Cells Space Invocation)
variable {extra : Extension} {u : Inventory} {top : Key} {g : Group u top extra} {space : Space} {mem : Memory}

def continuation (src : Context) (pc : Nat) (s : Slots) (xs : List Nat) (y n : Nat) : Continuation :=
  Machine.Frame.save ⟨src.proc,pc,s⟩ xs [] y n

inductive Stack (g : Group u top extra) (space : Space) (mem : Memory) (policy : RunPolicy) :
    Context → Cells → List Continuation → List Body.Saved → Prop where
  | nil : Stack g space mem policy g.root cells [] []
  | push (ok : Valid u g.keys src extra) (size : s.size = src.proc.decl.slots.length)
      (saved : Holds u.schema space mem (src.row pc) cells s)
      (join_ : binds src (callee : Context) (src.row pc) xs call y n)
      (site : src.proc.code[pc]? = some (.step (.call target [] xs []) y n))
      (child : (target,call.symbol) ∈ g.keys ∧ u.lookup (target,call.symbol) = some callee)
      (read : src.worker.fetch (Vive.C.label pc) = some (.call call))
      (path : Path src policy pc s) (pinned : Body.Same callee.worker (call.passed cells) active)
      (rest : Stack g space mem policy src cells ks cs) :
      Stack g space mem policy callee active (continuation src pc s xs y n :: ks) (⟨src.worker,cells,call⟩ :: cs)

inductive Related (g : Group u top extra) (space : Space) (mem : Memory) (policy : RunPolicy) : Next → Body.State → Prop where
  | running (ok : Valid u g.keys src extra)
      (size : s.size = src.proc.decl.slots.length)
      (path : Path src policy pc s) (point : Position u.schema space mem policy src pc cells s) (parents : Stack g space mem policy src cells ks cs) :
      Related g space mem policy (.next ⟨src.proc,pc,s⟩ ks mem) (.running src.worker ⟨Vive.C.label pc,cells⟩ cs)
  | returned (out : Holds u.schema space mem (results g.root.proc flag) cells s) :
      Related g space mem policy (.stop (.returned flag s) mem) (.returned flag cells)

variable {w : Context} {s : Slots} {cells : Cells} {policy : RunPolicy}

theorem Stack.update (parents : Stack g space mem policy w cells ks cs) (same : Body.Same w.worker cells after_) :
    Stack g space mem policy w after_ ks cs := by
  cases parents with
  | nil => exact .nil
  | push ok size saved join_ site child read path pinned rest =>
    exact .push ok size saved join_ site child read path (pinned.trans same) rest

theorem initial (g : Group u top extra) (size : args.size = g.root.proc.decl.args.length)
    (entry : Holds u.schema space mem (inputs g.root.proc) cells (entrySlots g.root.proc args)) :
    Related g space mem policy (.next (frame g.root.proc args) [] mem) (Body.start u.unit top.2 cells) := by
  have start := g.verified top g.member _ g.selected
  simp only [Body.start,(Inventory.contains g.selected).2,start.start]
  exact .running start (entrySlots_width size) (.enter (entrySlots_width size)) (.atLabel start.accepts.1 (entry.restrict start.accepts.2)) .nil

private theorem done (parents : Stack g space mem policy w cells ks cs) (out : Holds u.schema space mem (results w.proc flag) cells s)
    (site : w.proc.code[pc]? = some (.ret flag)) :
    ∃ next, advance u.graph policy ⟨w.proc,pc,s⟩ ks mem = .ok next ∧
      Related g space mem policy next (Body.finish flag cells cs) := by
  cases parents with
  | nil => exact ⟨_,by simp [advance,site,pure,Except.pure],.returned out⟩
  | @push src priorPC prior ss callee xs call y n target active rest more valid size held link used _ worker path kept parents =>
    have route : restores src w (src.row priorPC) xs call flag (if flag then y else n) := by
      have returned : w.returns flag := Array.any_eq_true'.mpr ⟨.ret flag,Array.mem_of_getElem? site,by simp⟩
      exact (link.2 flag).resolve_right (fun absent => absent returned)
    let after_ := SlotTransfer.restored ss xs s
    refine ⟨.next ⟨src.proc,if flag then y else n,after_⟩ rest mem,?_,?_⟩
    · simp [advance,site,continuation,restoreParents,after_,SlotTransfer.restored,pure,Except.pure]
    · simp only [Body.finish,route.1]
      exact .running valid ((SlotTransfer.restored_size ..).trans size)
        (path.next (.call used flag s)) (restored size route held kept out)
        (parents.update (Body.untouched worker _ _))

private theorem jumped {body : Body.Function} {b : Body.Block}
    (read : body.fetch label = some b) (ok : b.execute space cells body.vars = some pt) :
    Body.step space defs body ⟨label,cells⟩ stack = .running body pt stack := by
  cases b <;> first | contradiction | simp [Body.step,read,ok]

theorem positioned (valid : Valid u g.keys w extra)
    (size : s.size = w.proc.decl.slots.length) (path : Path w policy pc s)
    (point : Position u.schema space mem policy w pc cells s) (parents : Stack g space mem policy w cells ks cs) :
    (w.active pc ∧ Holds u.schema space mem (w.row pc) cells s) ∨
    ∃ next, advance u.graph policy ⟨w.proc,pc,s⟩ ks mem = .ok next ∧
      Related g space mem policy next (Body.step space u.unit w.worker ⟨Vive.C.label pc,cells⟩ cs) := by
  cases point with
  | atLabel inside held => exact .inl ⟨inside,held⟩
  | pending site read ran len point =>
    obtain ⟨taken,edge⟩ := ordinary (p := u.graph) (stack := ks) site ran
    rw [jumped read rfl]
    exact .inr ⟨_,taken,.running valid (len.trans size) (path.next edge) point parents⟩

theorem matched_internal (valid : Valid u g.keys w extra) (site : w.proc.code[pc]? = some i)
    (read : w.worker.fetch (Vive.C.label pc) = some b) (pair_ : Rule u g.keys w pc (w.row pc) i b)
    (size : s.size = w.proc.decl.slots.length) (path : Path w policy pc s) (held : Holds u.schema space mem (w.row pc) cells s)
    (parents : Stack g space mem policy w cells ks cs) :
    ∃ next, advance u.graph policy ⟨w.proc,pc,s⟩ ks mem = .ok next ∧
      Related g space mem policy next (Body.step space u.unit w.worker ⟨Vive.C.label pc,cells⟩ cs) := by
  cases pair_ with
  | returned out =>
    simp only [Body.step,read]
    exact done parents (held.restrict out) site
  | ordinary rule =>
    obtain ⟨k,ss,cc,⟨taken,edge⟩,next,inside,len,same⟩ := transition (stack := ks) size held site path rule
    rw [jumped read next]
    exact ⟨_,taken,.running valid len (path.next edge) (.atLabel inside same) (parents.update (Body.unchanged read next))⟩
  | @wrapped t name src i y n dst depth ps live shape room complete plan =>
    obtain ⟨ss,x,ran,len,run_,point⟩ := wrapped (policy := policy) size held live shape room complete plan
    obtain ⟨taken,edge⟩ := ordinary (p := u.graph) (stack := ks) site ran
    have next : (Body.Block.assign dst (.wrap src (depth+1) ps) (Vive.C.label y)).execute space cells w.worker.vars =
        some ⟨Vive.C.label y,Body.put cells dst x⟩ := by simp [Body.Block.execute,Body.Expr.eval,run_]
    rw [jumped read next]
    exact ⟨_,taken,.running valid (len.trans size) (path.next edge) point (parents.update (Body.unchanged read next))⟩
  | @packed name dst ids src y k m n ready room move jump target =>
    obtain ⟨mid,ss,cc,first,second,run_,len,sz,same⟩ := packed_move (policy := policy) size held room ready
    obtain ⟨taken,edge⟩ := ordinary (p := u.graph) (stack := ks) site first
    have next : (Body.Block.product ⟨true,dst,ids,0⟩ (Vive.C.label y)).execute space cells w.worker.vars =
        some ⟨Vive.C.label y,cc⟩ := by simp [Body.Block.execute,run_]
    rw [jumped read next]
    exact ⟨_,taken,.running valid (len.trans size) (path.next edge)
      (.pending move jump second (sz.trans len.symm) (.atLabel target.1 (same.restrict target.2)))
      (parents.update (Body.unchanged read next))⟩
  | @invoke target child xs call y n key found link =>
    have dest := g.verified _ key child found
    obtain ⟨src,dst⟩ := Inventory.contains found
    have resolved : findProc u.graph target = .ok child.proc := by rw [findProc,src]
    have internal := Option.isNone_iff_eq_none.mp dest.internal
    have form : call.form child.worker := link.1.1
    obtain ⟨ready,room,slots⟩ := entered link.1 held
    let childFrame := frame child.proc (gatherArgs s xs)
    refine ⟨.next childFrame (continuation w pc s xs y n :: ks) mem,?_,?_⟩
    · exact advance_call site (prepare_empty ..) resolved (by simp [internal])
    · simp only [Body.step,read,Body.enter,dst,form,ready,true_and,↓reduceIte,dest.start]
      exact .running dest room (.enter room) (.atLabel dest.accepts.1 (slots.restrict dest.accepts.2))
        (.push valid size held link site ⟨key,found⟩ read path (.refl _ _) parents)

theorem matched {g : Group u top} (valid : Valid u g.keys w)
    (size : s.size = w.proc.decl.slots.length) (path : Path w policy pc s) (point : Position u.schema space mem policy w pc cells s)
    (parents : Stack g space mem policy w cells ks cs) :
    ∃ next, advance u.graph policy ⟨w.proc,pc,s⟩ ks mem = .ok next ∧
      Related g space mem policy next (Body.step space u.unit w.worker ⟨Vive.C.label pc,cells⟩ cs) := by
  rcases (positioned valid size path point parents).symm with next | ⟨pcOK,held⟩
  · exact next
  obtain ⟨i,b,site,read,pair_|void⟩ := valid.sites pc pcOK
  · exact matched_internal valid site read pair_ size path held parents
  · exact void.elim

end ViveProofs.ABI.Mapped.Bodies
