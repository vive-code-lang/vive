-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.ObjectC.Partition.Edit
import Vive.Core.Native.ObjectC.Partition.Preserve
import Vive.Core.Native.ObjectC.Locals.Stability
import Vive.C.Objects.Group.Program

namespace Vive.Core.Native.ObjectC.Partition
open Reference Reference.ObjectCodec
open Machine (Scope Match Cells Packed)

open C.Objects.Group (perform Saved)
open C.Objects.Machine (Code)
open Locals (Frozen)
variable {ctx : Scope} {s : Slots} {m : Memory} {c : Cells} {code : Code} {pc y : Nat}

theorem transfer (rule : Rule ctx plan pc pins op y stmt) (st : Match ctx base m s c) (held : Ready ctx (phase plan pc) s c)
    (frozen : Frozen ctx c outer pins) (ran : runOp policy s m op = .ok out) :
    out.ok = true ∧ out.mem = m ∧ ∃ vals, Match ctx base m out.slots vals ∧ Ready ctx (phase plan y) out.slots vals ∧
      Frozen ctx vals outer pins ∧
      perform id resolve base code ⟨C.label pc,c,m.regions⟩ ks (some stmt) = .go code ⟨C.label y,vals,m.regions⟩ ks := by
  cases rule with
  | unpack row ok before after_ =>
    obtain ⟨v,src,rest⟩ := Result.bind_ok ran
    cases v <;> try contradiction
    cases rest
    rw [before] at held
    obtain ⟨store,opened⟩ := unpack st held ok src
    exact ⟨rfl,rfl,c,store,after_.symm ▸ opened,frozen,rfl⟩
  | pack row ok before after_ =>
    obtain ⟨vals,reads,done⟩ := Result.bind_ok ran
    cases done
    rw [before] at held
    obtain ⟨store,closed⟩ := pack st held reads
    exact ⟨rfl,rfl,c,store,after_.symm ▸ closed,frozen,rfl⟩
  | @flag _ dst off b row ok before after_ free target =>
    cases ran
    rw [before] at held
    obtain ⟨data,change,store,next⟩ := assign st held target b
    have limit : row.owner < c.size := st.size.symm ▸ ok.visible
    have safe : Locals.free pins (some row.owner) := by
      intro i hi h
      exact free (Option.some.inj h ▸ hi)
    have same := frozen.update (Machine.Change.set (origin := none) (v := .inline data) trivial) safe
      (fun _ h => h) (Locals.silent rfl)
    refine ⟨rfl,rfl,_,store,after_.symm ▸ next,same,?_⟩
    simp [perform,C.Objects.Locals.Block.eval,change,C.Objects.Locals.write,limit]

end Vive.Core.Native.ObjectC.Partition
