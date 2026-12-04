-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Typing.Loans.Stored.Rules

/-! Carrier storage follows the physical writes of an instruction.
    For an untouched carrier, the outgoing parent slot is unchanged
    because the carrier retains that parent in both logical frames. -/
namespace Vive.Core.Reference.Typed.Loans.Stored
open Typing
open FrameOccupancy.Composition (source_slot)
variable {g : Env} {f : Frame} {op : Op} {s : Slots} {i : Nat} {ids : List Nat}

private theorem gone (no : s[i]! = none) : Carries g f s i := by
  intro j _ _ _ v held
  rw [no] at held
  contradiction

private theorem unchanged (h : Carries g f s i) (rule : Rule g f op)
    (sep : Independent g op) (free : Avoids i op) (run : runOp policy s m op = .ok out) :
    Carries g (result g f op true) out.slots i := by
  intro j read decl slot v held
  have old := (context_kept (ok:=true) i free run).symm.trans slot
  have value : s[i]! = some v := by simpa only [CallInventory.value_eq_join,physical i free run] using held
  rw [rule.parent sep run read (sourced old) (sourced slot)]
  exact h j read decl old v value

private theorem group [Resources] (h : Carriers names g f s) (links : Links g f s)
    (frame : Realizes g f s) (rule : Rule g f op) (build : Build op owner ids)
    (edited : i ∈ ids ∨ (i = owner ∧ Packable names g owner ids)) (run : runOp policy s m op = .ok out) :
    Carries g next out.slots i := by
  obtain taken | ⟨rfl,packed⟩ := edited
  · have capture : Captures op i := by cases build <;> exact taken
    exact gone (removed rule.types.1 (.inl capture) run)
  exact packed.build frame h links rule build run

private theorem fields [Resources] (h : Carriers names g f s)
    (frame : Realizes g f s) (rule : Rule g f op) (expose : Opens op owner ids)
    (edited : i = owner ∨ (i ∈ ids ∧ Extractable names g op owner i))
    (run : runOp policy s m op = .ok out) (ok : out.ok) :
    Carries g next out.slots i := by
  obtain rfl | ⟨mem,mark,roots,normal,required⟩ := edited
  · exact gone (expose.erased run rule.types.1 ok)
  have write : Issues op i := by cases expose <;> exact mem
  have access := (rule.reads.2.1 _ write.port).1
  have regular : restoresOctets op = false := by cases expose <;> rfl
  simp only [Access,regular,normal,required,Bool.false_eq_true,↓reduceIte,false_or,false_and,or_false] at access
  have empty : s[i]! = none := by simpa using frame.presence access.2
  intro j read origin _ v held
  have source_ := roots.trans origin
  rw [expose.keeps rule source_ run j (.head _) read]
  exact expose.attached rule h mark source_ read run ok empty held

private theorem move (h : Carriers names g f s) (marked : tracks names (g.ty i))
    (rule : Rule g f (.move a b)) (edited : Edit names g (.move a b) i)
    (run : runOp policy s m (.move a b) = .ok out) : Carries g next out.slots i := by
  have diff := rule.types.1.1
  have seen := run
  obtain ⟨v,source,done⟩ := Result.bind_ok run
  obtain rfl | ⟨rfl,anchors⟩ := edited
  · apply gone
    cases done
    change ((s.set! i none).set! b (some v))[i]! = none
    rw [Ownership.set_other _ _ (Ne.symm diff)]
    exact (Ownership.move_at s [i] i).trans (if_pos (.head _))
  intro j read name _ val value
  have slot := rule.reads.2.2.2 _ (Option.mem_toList.mpr name)
  have carrier := h a (rule.types.1.2.1 ▸ marked) j read (anchors.trans name) slot v (source_slot source)
  have same : out.slots[j]! = s[j]! := by
    have free := rule.keeps read seen (by simp [Changes,Issues,Captures,Closes])
    simp only [CallInventory.value_eq_join,physical j free seen]
  rw [same]
  cases done
  cases written_value value
  exact carrier

theorem Carriers.step [Resources] (h : Carriers names g f s) (links : Links g f s)
    (frame : Realizes g f s) (rule : Rule g f op) (scope : Step names g op)
    (run : runOp policy s m op = .ok out) (ok : out.ok) : Carriers names g (result g f op true) out.slots := by
  intro i mark
  obtain edit | stable := scope.2.changed mark
  · unfold Edit at edit
    split at edit
    · exact group h links frame rule .record edit run
    · exact group h links frame rule .variant edit run
    · exact fields h frame rule .record edit run ok
    · exact fields h frame rule .variant edit run ok
    · exact move h mark rule edit run
    · exact gone (removed rule.types.1 (.inl edit) run)
    · contradiction
  exact unchanged (h i mark) rule scope.independent stable run

theorem step [Resources] (h : Carriers names g f s) (links : Links g f s) (rule : Rule g f op)
    (scope : Step names g op) (frame : Realizes g f s) (next : Realizes g post out.slots)
    (kept : KeptNames g s out.slots) (run : runOp policy s m op = .ok out) :
    let result_ := result g f op out.ok
    Links g result_ out.slots ∧ Carriers names g result_ out.slots := by
  dsimp only
  cases ok : out.ok
  · rw [runOp_refused run ok]
    have same : result g f op false = f := by unfold result updates; split <;> first | contradiction | rfl
    rw [same]
    exact ⟨links,h⟩
  refine ⟨?_,h.step links frame rule scope run ok⟩
  obtain direct | opening := scope.1
  · rw [←ok]
    exact links.primitive rule direct frame kept run
  obtain ⟨a,ids,open_,normal,at_⟩ := opened opening
  obtain ⟨mark,j,origin,read⟩ := anchored at_
  exact open_.links rule normal links h mark origin read frame next kept run ok

end Vive.Core.Reference.Typed.Loans.Stored
