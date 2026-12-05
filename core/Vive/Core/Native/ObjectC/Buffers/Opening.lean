-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.ObjectC.Buffers.Shape

namespace Vive.Core.Native.ObjectC.Buffers
open Reference Reference.Library
open C.Resources.Factory (Gate)
variable {p : Checked} {policy : RunPolicy} {q : CheckedProc} {m : Memory} {g : Gate}

abbrev input (g : Gate) (r : Nat) : Option Value := some (.byteView ⟨r,0,g.data.size⟩)
private abbrev begin_ (g : Gate) (r : Nat) : Slots := #[input g r,none]
private def viewed (g : Gate) (r : Nat) : Slots :=
  #[input g r,some (.byteView ⟨r,if g.count.toNat == 0 then 0 else g.first.toNat,g.count.toNat⟩)]
private abbrev opening (g : Gate) : Core.Op := .object (.view 1 0 (.lit g.first) (.lit g.count) ⟨⟨1,1,[]⟩,.fromBytes⟩)

private theorem view (g : Gate) (r : Nat) :
    runOp policy (begin_ g r) m (opening g) =
      .ok ⟨g.admits,if g.admits then viewed g r else begin_ g r,m⟩ := by
  have got : readByteView (begin_ g r) 0 = .ok ⟨r,0,g.data.size⟩ := rfl
  rw [opening,runOp,objectOp,got]
  by_cases h : g.first.toNat + g.count.toNat ≤ g.data.size
  all_goals simp [Gate.admits,readArg,ByteView.window,← Nat.not_le,h,bind,Except.bind,pure,Except.pure,viewed,Nat.mod_one] <;> rfl

theorem opened (body : Body q (openCode g) 1) (r : Nat) :
    Returns p policy 4 (Machine.frame q #[input g r]) m g.admits #[input g r] m := by
  rw [Machine.frame,entry_vacant_locals body.vacant]
  change Returns p policy 4 ⟨q,0,begin_ g r⟩ _ _ _ _
  have ran := view (policy := policy) (m := m) g r
  cases yes : g.admits with
  | false =>
    rw [yes] at ran
    exact ⟨begin_ g r,(step (body.site 0) ran).trans (ret (body.site 2)),rfl⟩
  | true =>
    rw [yes] at ran
    refine ⟨begin_ g r,?_,rfl⟩
    calc
      _ = run p policy q m 3 3 (viewed g r) := step (body.site 0) ran
      _ = run p policy q m 2 4 (begin_ g r) := step (ok := true) (body.site 3) rfl
      _ = run p policy q m 1 1 (begin_ g r) := jump (body.site 4)
      _ = _ := ret (body.site 1)

theorem Guarded.entry (s : Guarded p next g q) (args : Slots) :
    entrySlots q args = args ++ #[input g s.region] := by
  unfold entrySlots
  congr 1
  let f := fun (v : Option ByteSource) => (v.bind (initialView args)).map Value.byteView
  change q.decl.locals.toArray.map (fun x => f x.byteSource) = _
  apply Array.toList_inj.mp
  have h := congrArg (List.map f) s.literal
  simpa [List.map_map,Function.comp_def,f,initialView] using h

theorem Guarded.site (s : Guarded p next g q) (i : Nat) :
    q.code[i]? = (gatedCode s.probe.name s.worker.name)[i]? := by
  rw [← Array.getElem?_toList,s.same]

end Vive.Core.Native.ObjectC.Buffers
