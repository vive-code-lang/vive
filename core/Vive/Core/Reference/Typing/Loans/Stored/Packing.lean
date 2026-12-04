-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Typing.Loans.Stored.Carriers

/-! Packing uses the exact value of each operand. The typing duty
    relates every descriptor to the anchor, and excludes consuming
    the anchor as a field of its own carrier. -/
namespace Vive.Core.Reference.Typed.Loans.Stored
open Typing
open FrameOccupancy.Composition (Attached layout plain source_slot)
variable {g : Env} {f : Frame} {s : Slots} {i j : Nat} {ids : List Nat}

def Packable (names : List String) (g : Env) (dst : Nat) (ids : List Nat) :=
  ∀ i ∈ ids, readType (g.ty i) ∨ plain g.records (layout g.records (g.ty i)) ∨
    (tracks names (g.ty i) ∧ g.roots i = g.roots dst)

instance : Decidable (Packable names g dst ids) := by unfold Packable; infer_instance

theorem Packable.field [Resources] (ok : Packable names g dst ids)
    (frame : Realizes g f s) (carriers : Carriers names g f s) (links : Links g f s)
    (product : Product g f dst ids true) (root : g.roots dst = some (.exact j none)) (read : readType (g.ty j))
    (member : i ∈ ids) (live : s[i]! = some v) : Attached s[j]! v := by
  obtain ⟨holds,_,rules⟩ := product _ (Option.mem_toList.mpr root)
  obtain ⟨k,at_⟩ := List.getElem?_of_mem member
  have rule := rules (i,k) (List.mem_zipIdx_iff_getElem?.mpr at_)
  obtain kind | other | ⟨mark,anchors⟩ := ok i member
  · have outside := (holds j (.head _)).2
    have apart : j ≠ i := fun eq => outside (eq.symm ▸ member)
    simp only [read_loan kind,if_true] at rule
    exact attached links read kind apart (rule True.intro) live
  · exact ((frame.slot i).typed _ live).plain other
  rw [root] at anchors
  simp only [owned mark,Bool.false_eq_true,if_false,anchors,Option.isSome_some,Option.map_some] at rule
  exact carriers i mark j read anchors ((rule True.intro).2 True.intro) _ live

private theorem field_value (done : ids.mapM (liveAt s) = .ok fields) (member : v ∈ fields) :
    ∃ i ∈ ids, s[i]! = some v := by
  induction ids generalizing fields with
  | nil => cases done; contradiction
  | cons i ids ih =>
    rw [List.mapM_cons] at done
    obtain ⟨_,read,done⟩ := Result.bind_ok done
    obtain ⟨_,next,done⟩ := Result.bind_ok done
    cases done
    obtain rfl | later := List.mem_cons.mp member
    · exact ⟨i,.head _,source_slot read⟩
    obtain ⟨k,at_,slot⟩ := ih next later
    exact ⟨k,.tail _ at_,slot⟩

inductive Build : Op → Nat → List Nat → Prop
  | record : Build (.pack dst fields) dst fields
  | variant : Build (.inject dst t fields) dst fields

theorem Build.values (build : Build op dst ids) (run : runOp policy s m op = .ok out)
    (field : ∀ i ∈ ids, ∀ v, s[i]! = some v → Attached base v) (held : out.slots[dst]! = some v) :
    Attached base v := by
  have children {vs} (ok : ids.mapM (liveAt s) = .ok vs) : ∀ val ∈ vs, Attached base val := by
    intro val where_
    obtain ⟨i,member,eq⟩ := field_value ok where_
    exact field i member val eq
  cases build <;> obtain ⟨vs,ok,done⟩ := Result.bind_ok run <;> cases done <;> cases written_value held
  · exact .records (children ok)
  exact .records (List.forall_mem_cons.mpr ⟨.plain rfl,children ok⟩)

theorem Packable.build [Resources] (pack : Packable names g dst ids)
    (frame : Realizes g f s) (carriers : Carriers names g f s) (links : Links g f s)
    (rule : Rule g f op) (build : Build op dst ids) (run : runOp policy s m op = .ok out) :
    Carries g next out.slots dst := by
  intro j read origin _ v held
  have product : Product g f dst ids true := by cases build <;> exact rule.reads.2.2.2.1
  have keep := ((product _ (Option.mem_toList.mpr origin)).1 j (.head _)).2
  have free : ¬Changes op j := by cases build <;> simpa [Changes,Issues,Captures,Closes] using keep
  have old : out.slots[j]! = s[j]! := by simp only [CallInventory.value_eq_join,physical j (rule.keeps read run free) run]
  rw [old]
  exact build.values run (fun _ mem _ live => pack.field frame carriers links product origin read mem live) held

end Vive.Core.Reference.Typed.Loans.Stored
