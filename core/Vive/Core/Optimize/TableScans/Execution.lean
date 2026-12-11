-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Optimize.TableScans.Lookup
import Vive.Core.ReferenceHistory

namespace Vive.Core.TableScans
open Reference

private def update (s : Slots) (value : Option UInt64) :=
  (value.map fun w => s.set! 0 (some (.word w))).getD s

theorem Lookup.run_op (a : Lookup proc) (arg : readArg s (.reg 0) = .ok index) :
    let value := a.table.words[index.toNat]?
    runOp policy s mem (.lookup 0 a.table) =
      .ok ⟨value.isSome, (value.map fun w => s.set! 0 (some (.word w))).getD s, mem⟩ := by
  cases found : a.table.words[index.toNat]? <;>
    simp [runOp,arg,found,bind,Except.bind,pure,Except.pure]

private theorem Lookup.step (a : Lookup proc) (read : readArg s (.reg 0) = .ok index)
    (next : RawStep proc policy 0 s dst out) :
    let value := a.table.words[index.toNat]?
    proc.code[dst]? = some (.ret value.isSome) ∧ out = update s value := by
  cases next with
  | jump site | windowRefused site | call site _ _ => simp [a.load] at site
  | op site ran =>
    rw [a.load] at site
    cases Option.some.inj site
    rw [a.run_op read] at ran
    cases ran
    cases val : a.table.words[index.toNat]? <;> simp [a.hit,a.miss,val,update]
  | denied site why | scheduled site why =>
    rw [a.load] at site
    cases Option.some.inj site
    cases why

theorem Lookup.history (a : Lookup proc) (read : readArg s (.reg 0) = .ok index)
    (ran : Analysis.Visit (RawStep proc policy) s pc out) (ret : proc.code[pc]? = some (.ret ok)) :
    let value := a.table.words[index.toNat]?
    ok = value.isSome ∧ out = (value.map fun w => s.set! 0 (some (.word w))).getD s := by
  let value := a.table.words[index.toNat]?
  have visit : (pc = 0 ∧ out = s) ∨
      (proc.code[pc]? = some (.ret value.isSome) ∧ out = update s value) := by
    clear ret
    induction ran with
    | entry => exact .inl ⟨rfl,rfl⟩
    | next _ edge ih =>
      rcases ih with ⟨rfl,rfl⟩ | ⟨halt,_⟩
      · exact .inr (a.step read edge)
      · cases edge <;> simp [halt] at *
  rcases visit with ⟨rfl,_⟩ | ⟨halt,held⟩
  · rw [a.load] at ret
    cases ret
  · simpa [ret,update] using And.intro halt held

open Reference.Machine

/-- A qualified literal accessor executes its checked lookup and returns in two
    machine steps. The original continuation receives the unchanged memory and
    the original word on refusal, or the selected table word on success. -/
theorem Lookup.exec_lookup (a : Lookup proc) (read : readArg slots (.reg 0) = .ok index)
    (stack : List Continuation) :
    exec program policy (fuel+2) ⟨proc,0,slots⟩ stack mem =
      let value := a.table.words[index.toNat]?
      let after := (value.map fun w => slots.set! 0 (some (.word w))).getD slots
      match stack with
      | [] => .ok (.returned value.isSome after,mem)
      | k :: rest =>
        exec program policy fuel
          ⟨k.caller.proc, (if value.isSome then k.yes else k.no),
            restoreArgs k.caller.slots k.args (restoreParents k.parents after)⟩ rest mem := by
  cases found : a.table.words[index.toNat]? <;> cases stack <;>
    simp [exec,advance,a.load,a.run_op read,found,a.hit,a.miss,bind,Except.bind,pure,Except.pure]

/-- A singleton caller sees the selected word on success and keeps the key on refusal. -/
theorem Lookup.exec_key (a : Lookup proc) (key : UInt64) :
    let value := a.table.words[key.toNat]?
    exec program policy (fuel+2) ⟨proc,0,#[some (.word key)]⟩ [] mem =
      .ok (.returned value.isSome #[some (.word (value.getD key))],mem) := by
  have arg : readArg #[some (.word key)] (.reg 0) = .ok key := rfl
  rw [a.exec_lookup arg []]
  cases a.table.words[key.toNat]? <;> rfl

end Vive.Core.TableScans
