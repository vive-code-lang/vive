-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Framed.Grants.Origins

/-! The actual serial caller supplies the logical grant’s value,
    with the full operand history and the selected receiver from
    the original field or indexed path. -/
namespace Vive.Compiler.Correspondence.Framed
open Core Reference
open Frame.Order.Serial (Entry Joint Stack Visit)
namespace Grants
variable {p : Frame.Order.Program} {worker : Entry σ} {policy : RunPolicy} {oracle : Provider.Oracle σ} {at_ : Visit σ}

def Loaned (r : Bound plan inv p worker.proc e input) (policy : RunPolicy) (oracle : Provider.Oracle σ) (at_ : Visit σ) : Prop :=
  match r.supply.method with
  | none => ∀ v, liveAt at_.slots r.supply.full = .ok v → Sourced r policy oracle at_ v
  | some method => ∃ v raw item m effect, Sourced r policy oracle at_ v ∧ (raw = v ∨ raw = .reference v) ∧
      Image at_.slots raw m method item effect.mem ∧ Frame.Order.Event.primitive m effect ∈ at_.events ∧
      liveAt at_.slots r.supply.full = .ok item

def Acquired (r : Bound plan inv p worker.proc e input) (policy : RunPolicy) (oracle : Provider.Oracle σ) (at_ : Visit σ) :=
  Loaned r policy oracle at_ ∧ Contains at_.slots at_.events r.supply.full {} r.descriptor r.supply.projection

theorem Presented.acquired {r : Bound plan inv p worker.proc e input}
    (got : Presented r policy start at_.slots at_.events seen) (width : Indexed.Residents.Width worker)
    (now : at_.here p policy oracle worker inv.pc) : Acquired r policy oracle at_ := by
  have find_ := got.image
  refine ⟨?_,got.projection⟩
  unfold Loaned Contains at *
  cases h : r.supply.method with
  | none =>
    rw [h] at find_
    exact fun _ v => r.originates width now (find_.trans v)
  | some method =>
    rw [h] at find_
    obtain ⟨v,raw,item,m,eff,read_,sent⟩ := find_
    exact ⟨v,raw,item,m,eff,r.originates width now read_,sent⟩

end Grants

theorem Body.Properties.serial_grants {f : Machine.Frame} {b : Body s ctx g f.proc} (claims : b.Properties)
    (program : readProgram s f.proc.decl.origin = .ok prog)
    (width : f.slots.size = f.proc.decl.slots.length)
    (prefix_ : Provider.Prefix g policy oracle root args mem state f ks current host)
    (call : f.proc.code[f.pc]? = some (.step (.call n ts supplied_ ws) y no)) :
    ∃ i entry before issued events seen,
      Stack g policy oracle ⟨root,args,mem,state⟩ ⟨f.proc,entry,before,issued⟩ ks ∧
      Joint (Frame.Expansion.source b) policy oracle ⟨f.proc,entry,before,issued⟩ i f.pc f.slots events current host ∧
      Capture.Record (Frame.Expansion.source b) f.proc policy (entrySlots f.proc entry) f.slots events i seen ∧
      ∀ site ∈ prog.calls.toList, ∀ inv, site.call b.script = .ok inv → inv.pc = i →
        inv.Applied ctx f.slots n ts supplied_ ws ∧
        ∀ pair ∈ site.arguments.expanded.zip site.arguments.inputs, Grants.Needed pair →
          ∃ x : Grants.Bound site inv (Frame.Expansion.source b) f.proc pair.1 pair.2,
            Grants.Presented x policy (entrySlots f.proc entry) f.slots events seen ∧
            Grants.Acquired (worker:=⟨f.proc,entry,before,issued⟩) x policy oracle ⟨f.pc,f.slots,events,current,host⟩ := by
  obtain ⟨entry,before,issued,events,i,saved,now⟩ := b.ordered.joint_prefix width prefix_
  have size := now.active.actual.size.symm.trans width
  obtain ⟨seen,pts⟩ := now.lexical.points
  rw [size] at pts
  refine ⟨i,entry,before,issued,events,seen,saved,now,pts,?_⟩
  intro site known inv here place
  subst i
  have use_ := now.active.actual
  have eq := b.applied_here size use_ now.reached now.lexical call inv (Invocation.between_form here) rfl
  refine ⟨eq,?_⟩
  intro pair member need
  obtain ⟨v⟩ := ((claims.calls prog program _ known).protection here).2.2 pair member need
  have given : Grants.Presented v policy (entrySlots f.proc entry) f.slots events seen :=
    v.presented eq size use_ call pts
  refine ⟨v,given,?_⟩
  exact Grants.Presented.acquired (worker:=⟨f.proc,entry,before,issued⟩) (at_:=⟨f.pc,f.slots,events,current,host⟩) given size now

end Vive.Compiler.Correspondence.Framed
