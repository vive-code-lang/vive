-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.ObservedActions

/-! Retain both the lexical and physical location at each point of
    one serial activation. Advancing an authored action identifies
    its matching operator in the physical instruction stream. -/
namespace Vive.Compiler.Correspondence.Frame.Order
open Core Reference

theorem SourceTick.chose {p : Program}
    (tick : SourceTick p q policy i s before j t log) (last : log = before ++ [sample])
    (moved : i ≠ j) (site : p.read i = some (.step op y n)) :
    j = (if sample.status then y else n) := by
  cases tick with
  | stay | localTransfer => contradiction
  | jump src => rw [src] at site; cases site
  | act src one =>
    cases Option.some.inj (src.symm.trans site)
    have eq := List.append_cancel_left last
    cases eq
    rw [one.status]

namespace Serial
variable {σ : Type}

inductive Joint (p : Program) (policy : RunPolicy) (oracle : Provider.Oracle σ) (entry : Entry σ) :
    Nat → Nat → Slots → List Event → Memory → σ → Prop where
  | first : Joint p policy oracle entry 0 0 (entrySlots entry.proc entry.args) [] entry.mem entry.host
  | jump (prior : Joint p policy oracle entry i pc slots log m h)
      (fetch : entry.proc.code[pc]? = some (.jump dst))
      (source : SourceTick p entry.proc policy i slots log j slots log)
      (pair : i ≠ j → Corresponding p entry.proc i pc)
      (reached : Reached p entry.proc j dst) : Joint p policy oracle entry j dst slots log m h
  | act (prior : Joint p policy oracle entry i pc slots log m h)
      (fetch : entry.proc.code[pc]? = some (.step op y n))
      (act : Performs p.graph entry.proc.decl policy slots op event ok more)
      (effect : EffectOf p.graph policy oracle event m h mem host)
      (source : SourceTick p entry.proc policy i slots log j more (log++[event]))
      (pair : i ≠ j → Corresponding p entry.proc i pc)
      (reached : Reached p entry.proc j (if ok then y else n)) :
      Joint p policy oracle entry j (if ok then y else n) more (log++[event]) mem host

variable {p : Program} {policy : RunPolicy} {oracle : Provider.Oracle σ} {entry : Entry σ}

theorem Joint.reached (at_ : Joint p policy oracle entry i pc slots log m h) : Reached p entry.proc i pc := by
  cases at_ <;> first | assumption | exact .root (by simp)

theorem Joint.active (s : Joint p policy oracle entry i pc slots log m h) :
    Activation p.graph policy oracle entry pc slots log m h := by
  induction s with
  | first => exact ⟨.start,.nil⟩
  | jump _ hit _ _ _ ih => exact ⟨ih.actual.jump hit,ih.effects⟩
  | act _ site act effect _ _ _ ih => exact ⟨ih.actual.act site act,ih.effects.append (.cons effect .nil)⟩

theorem Joint.lexical (s : Joint p policy oracle entry i pc slots log m h) :
    Projected p entry.proc policy (entrySlots entry.proc entry.args) i slots log := by
  induction s with
  | first => exact .start
  | jump _ _ next _ _ ih | act _ _ _ _ next _ _ ih => exact ih.tick next

theorem Activation.joint (at_ : Activation p.graph policy oracle entry pc slots log m h)
    (order : Valid p entry.proc) (width : slots.size = entry.proc.decl.slots.length) :
    ∃ i, Joint p policy oracle entry i pc slots log m h := by
  obtain ⟨actual,effects⟩ := at_
  have size := actual.size.symm.trans width
  clear width
  induction actual generalizing m h with
  | start => cases effects; exact ⟨0,.first⟩
  | jump prior hit ih =>
    obtain ⟨i,vis⟩ := ih effects
    obtain ⟨j,loc,tick,match_⟩ := order.advance_with_site size prior vis.reached (.jump hit)
    exact ⟨j,.jump vis hit tick match_ loc⟩
  | act prior hit run ih =>
    obtain ⟨_,_,prev,one⟩ := effects.last
    obtain ⟨i,vis⟩ := ih prev
    obtain ⟨j,loc,tick,match_⟩ := order.advance_with_site size prior vis.reached (.act hit run)
    exact ⟨j,.act vis hit run one tick match_ loc⟩
  | localTransfer _ no => contradiction

structure Visit (σ : Type) where
  pc : Nat
  slots : Slots
  events : List Event
  mem : Memory
  host : σ

abbrev Visit.here (visit : Visit σ) (p : Frame.Order.Program) (policy : RunPolicy) (oracle : Provider.Oracle σ)
    (worker : Entry σ) (at_ : Nat) :=
  Joint p policy oracle worker at_ visit.pc visit.slots visit.events visit.mem visit.host

/-- Both visits belong to a serial activation. Its intervening
    actions form a nonempty history with these precise endpoints. -/
def Visit.Before (g : Checked) (policy : RunPolicy) (oracle : Provider.Oracle σ) (v w : Visit σ) :=
  ∃ tail_, tail_ ≠ [] ∧ v.events++tail_ = w.events ∧ Effects g policy oracle tail_ v.mem v.host w.mem w.host

theorem Visit.Before.one {pc : Nat} {slots : Slots} (effect : EffectOf g policy oracle e m h n j) :
    Visit.Before g policy oracle ⟨pc,slots,log,m,h⟩ ⟨dst,out,log++[e],n,j⟩ :=
  ⟨[e],by simp,rfl,.cons effect .nil⟩

theorem Visit.Before.trans (prior : Visit.Before g policy oracle v w) (next : Visit.Before g policy oracle w t) :
    Visit.Before g policy oracle v t := by
  obtain ⟨xs,ne,a,first⟩ := prior
  obtain ⟨ys,_,b,last⟩ := next
  exact ⟨xs++ys,by simp [ne],by rw [←List.append_assoc,a,b],first.append last⟩

theorem Visit.Before.ordered (prior : Visit.Before g policy oracle v w) :
    v.events <+: w.events ∧ v.events.length < w.events.length := by
  obtain ⟨xs,ne,log,_⟩ := prior
  rw [←log]
  exact ⟨List.prefix_append ..,by cases xs <;> first | contradiction | simp⟩

end Serial

theorem Valid.joint_prefix {f : Machine.Frame} (valid : Valid s f.proc) (size : f.slots.size = f.proc.decl.slots.length)
    (run : Provider.Prefix s.graph policy oracle q args m h f ks mem host) :
    ∃ initial before entry events i,
      Serial.Stack s.graph policy oracle ⟨q,args,m,h⟩ ⟨f.proc,initial,before,entry⟩ ks ∧
      Serial.Joint s policy oracle ⟨f.proc,initial,before,entry⟩ i f.pc f.slots events mem host := by
  obtain ⟨_,_,_,events,save,act⟩ := Serial.current run
  obtain ⟨i,here⟩ := act.joint valid size
  exact ⟨_,_,_,events,i,save,here⟩

end Vive.Compiler.Correspondence.Frame.Order
