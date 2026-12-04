-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Framed.Indexed.Parents.Marks
import Vive.Compiler.Correspondence.Framed.Indexed.Residents.Reply
import Vive.Core.Reference.ObjectCodec.Observed

/-! Recover the actual visit at the operation that produced a
    materialized value. Subsequent effects may change its origin;
    the consuming slot retains the issued value. -/
namespace Vive.Compiler.Correspondence.Framed.Indexed.Parents
open Core Reference
open Frame.Order (EffectOf Performs)
open Frame.Order.Serial (Visit Entry Stack Issued Action)

def Writer.value (v : Visit σ) (item : Reference.Value) : Writer → Prop
  | .copy cp => readPlace v.slots cp.src cp.path = .ok item
  | .view src idx shape => ∃ parent i,
    readByteView v.slots src = .ok parent ∧ readArg v.slots idx = .ok i ∧ ObjectCodec.ValueAt shape v.mem parent i.toNat item

variable {σ : Type} {p : Frame.Order.Program} {policy : RunPolicy} {oracle : Provider.Oracle σ}
  {worker root : Entry σ} {at_ : Visit σ} {a : Action σ} {s : Slots} {w : Writer} {m : Mark}

def delivery (old : Visit σ) (dst : Nat) (item : Reference.Value) :=
  Effect.mk true (old.slots.set! dst (some item)) old.mem

/-- The first event of the suffix is the actual publication of the
    source item in its consuming slot. The remaining events connect
    the resulting memory and host to the current lookup. -/
def Posted (p : Frame.Order.Program) (policy : RunPolicy) (oracle : Provider.Oracle σ) (worker : Entry σ)
    (old now : Visit σ) (dst : Nat) (item : Reference.Value) :=
  let out := delivery old dst item
  ∃ op yes no rest, dst < old.slots.size ∧ worker.proc.code[old.pc]? = some (.step op yes no) ∧
    runOp policy old.slots old.mem op = .ok out ∧ old.events ++ (.primitive old.mem out::rest) = now.events ∧
    Frame.Order.Effects p.graph policy oracle rest old.mem old.host now.mem now.host

theorem Posted.before {old now : Visit σ} (h : Posted p policy oracle worker old now dst item) :
    Visit.Before p.graph policy oracle old now := by
  obtain ⟨_,_,_,suffix,_,_,_,order,ran⟩ := h
  exact ⟨_::suffix,by simp,order,.cons .primitive ran⟩

theorem Posted.step {old now : Visit σ} (h : Posted p policy oracle worker old now dst item) :
    let out := old.slots.set! dst (some item)
    liveAt out dst = .ok item ∧ ∃ pc, Machine.advance p.graph policy ⟨worker.proc,old.pc,old.slots⟩ ks old.mem =
      .ok (.next ⟨worker.proc,pc,out⟩ ks old.mem) := by
  obtain ⟨_,y,_,_,width,op,ran,_⟩ := h
  exact ⟨by simp [liveAt,Array.set!_eq_setIfInBounds,width],y,Frame.Order.proceed (f:=⟨worker.proc,old.pc,old.slots⟩) op ran⟩

private theorem primitive (ran : Performs g dec policy s op e ok t) (post : e = .primitive mem out) :
    runOp policy s mem op = .ok out ∧ t = out.slots := by
  subst e
  cases ran
  exact ⟨by assumption,rfl⟩

private theorem primitiveEffect (eff : EffectOf g policy oracle e mem h after next) (post : e = .primitive mem out) :
    after = out.mem ∧ next = h := by
  subst e
  cases eff
  exact ⟨rfl,rfl⟩

private theorem copy {cp : Residents.Copy} (called : Performs g decl policy s (cp.op dst) e ok t)
    (eff : EffectOf g policy oracle e mem h after host) :
    ∃ item, readPlace s cp.src cp.path = .ok item ∧ e = .primitive mem ⟨true,s.set! dst (some item),mem⟩ := by
  cases called with
  | denied _ => contradiction
  | scheduled obs => cases obs
  | primitive raw =>
    cases eff
    obtain ⟨v,member,rfl⟩ := Residents.Copy.read raw
    exact ⟨v,member,rfl⟩

private theorem view (cur : ObjectCodec.Current g ⟨q,pc,s⟩ mem) (op : q.code[pc]? = some (.step (.object (.read dst src idx shape)) y n))
    (ran : Performs g q.decl policy s (.object (.read dst src idx shape)) e ok t)
    (eff : EffectOf g policy oracle e mem state after host) (success : ok) :
    ∃ v i item, readByteView s src = .ok v ∧ readArg s idx = .ok i ∧
      ObjectCodec.ValueAt shape mem v i.toNat item ∧ e = .primitive mem ⟨true,s.set! dst (some item),mem⟩ := by
  cases ran with
  | denied _ => contradiction
  | scheduled obs => cases obs
  | primitive raw =>
    cases eff
    obtain ⟨v,i,slot,index,result⟩ := cur.observedRead op raw
    rcases result with ⟨item,value,rfl⟩ | ⟨_,rfl⟩
    · exact ⟨v,i,item,slot,index,value,rfl⟩
    · contradiction

private theorem provided (issue : Issued a p policy oracle worker lo hi (w.op dst) y n)
    (edge : w.edge lo hi n) (types : Typed p.graph policy oracle root) (saved : Stack p.graph policy oracle root worker ks) :
    ∃ item, w.value a.prior item ∧ a.event = .primitive a.prior.mem (delivery a.prior dst item) := by
  cases w with
  | copy cp => exact copy issue.source issue.effect
  | view src idx shape =>
    obtain ⟨actual,eq,match_⟩ := Frame.Homes.objectRead issue.match_
    have fetch := issue.step
    have ran := issue.ran
    rw [eq] at fetch ran
    have prior := issue.here.active
    have cur := types.current saved prior
    have same := Frame.Homes.same_read match_ (Frame.Homes.knowledge (prior.actual.size.symm.trans cur.width) prior.actual.visit)
    obtain ⟨parent,i,item,slot,num,val,set⟩ := view cur.view fetch ran issue.effect (issue.accepted (of_decide_eq_true edge))
    exact ⟨item,⟨parent,i,slot,same.trans num,val⟩,set⟩

theorem Supplies.previous (replay : Supplies m p worker.proc dst first last)
    (types : Typed p.graph policy oracle root) (saved : Stack p.graph policy oracle root worker ks)
    (now : at_.here p policy oracle worker i) (lo : m.pc < i) (hi : i ≤ last) :
    ∃ old item, old.here p policy oracle worker m.pc ∧ Posted p policy oracle worker old at_ dst item ∧
      m.writer.value old item ∧ liveAt at_.slots dst = .ok item := by
  obtain ⟨y,n,op,edge⟩ := replay.held.site
  obtain ⟨a,issued,rest⟩ := now.previous replay.held.order op lo hi
  obtain ⟨item,value,event⟩ := provided issued edge types saved
  obtain ⟨ran,slot⟩ := primitive issued.ran event
  obtain ⟨same,host⟩ := primitiveEffect issued.effect event
  obtain ⟨suffix,order,effects⟩ := rest.effects
  rw [same,host] at effects
  rw [event] at order
  have bound : m.dst < a.prior.slots.size := (types.current saved issued.here.active).width.symm ▸ replay.held.width
  rw [←replay.slot]
  refine ⟨a.prior,item,issued.here,⟨_,_,_,suffix,bound,issued.step,ran,order,effects⟩,value,?_⟩
  rw [rest.kept replay.held.stable,slot]
  simp [delivery,liveAt,Array.set!_eq_setIfInBounds,bound]

end Vive.Compiler.Correspondence.Framed.Indexed.Parents
