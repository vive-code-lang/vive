-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Dialogue.Method
import Vive.Core.Reference.Provider.Calls.Check
import Vive.Core.Reference.FrameOccupancy.Composition

/-! Read the compiler policy and the physical frame certificate
    of an isolated, ordinary, fault-free callback. -/
namespace Vive.Core.Reference.Library.Dialogue

open Provider (Invocation)
open FrameOccupancy.Composition (Inputs)
variable {f : Method p dst}

structure Worker (source : Program) (f : Method p dst) where
  isolated : Provider.Calls.Selection p f.name .isolated
  local_ : Provider.Calls.unlinked p isolated.restrictions
  clear : Provider.Calls.discharges p isolated.restrictions
  frames : FrameOccupancy.Composition.Certificate source p f.name

def worker? (source : Program) (f : Method p dst) : Option (Worker source f) := do
  let s ← Provider.Calls.select? p f.name .isolated
  if h : Provider.Calls.unlinked p s.restrictions ∧ Provider.Calls.discharges p s.restrictions then
    let frames ← (FrameOccupancy.Composition.certify source p f.name).toOption
    return ⟨s,h.1,h.2,frames⟩
  none

theorem Method.selected (f : Method p dst) : p.findProc? f.name = some f.proc := by
  rw [Checked.findProc?_eq]
  exact Provider.resolved f.found

theorem Worker.plain (v : Worker source f) : f.proc.decl.nativeLeaf = none := by
  apply Provider.Calls.isolated (Provider.Calls.no_imports v.local_) v.isolated.closed (Provider.Calls.member_of f.selected)
  rw [Provider.Calls.name_of f.selected]
  exact v.isolated.allowed

theorem Worker.pure_iff (v : Worker source f) :
    Invocation p policy oracle f.proc xs m h stop mem k ↔
      k = h ∧ ∃ fuel, Machine.exec p policy fuel (Machine.frame f.proc xs) [] m = .ok (stop,mem) := by
  simp only [Invocation,v.plain]
  exact v.isolated.isolated f.selected v.local_

theorem slot {i : Nat} (r : FrameOccupancy.Composition.Returned d args ok slots) (h : d.args[i]?.any (d.liveOnExit ok)) :
    ∃ value, slots[i]! = some value := by
  cases arg : d.args[i]? with
  | none => simp [arg] at h
  | some s =>
    have live := r.present i s arg
    simp only [arg,Option.any_some] at h
    rw [h,← CallInventory.value_eq_join] at live
    exact Option.isSome_iff_exists.mp live


theorem vacant {i : Nat} (r : FrameOccupancy.Composition.Returned d args ok slots)
    (h : d.args[i]?.any (fun a => !d.liveOnExit ok a)) : slots[i]! = none := by
  cases arg : d.args[i]? with
  | none => simp [arg] at h
  | some s =>
    have live := r.present i s arg
    simp only [arg,Option.any_some,Bool.not_eq_true'] at h
    rw [h,← CallInventory.value_eq_join] at live
    exact Option.not_isSome_iff_eq_none.mp (by simp [live])

theorem Worker.returns (v : Worker source f) (inputs : Inputs p.records f.proc.decl args)
    (run : Invocation p policy oracle f.proc args m h stop mem k) :
    ∃ ok slots, stop = .returned ok slots ∧ FrameOccupancy.Composition.Returned f.proc.decl args ok slots := by
  obtain ⟨_,fuel,raw⟩ := v.pure_iff.mp run
  simp only [Invocation,v.plain] at run
  obtain ⟨ok,slots,rfl⟩ := v.isolated.ordinary f.selected v.clear run
  exact ⟨ok,slots,rfl,FrameOccupancy.Composition.returned v.frames f.selected inputs raw⟩

end Vive.Core.Reference.Library.Dialogue
