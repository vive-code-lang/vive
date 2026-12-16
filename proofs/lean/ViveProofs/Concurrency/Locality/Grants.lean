-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Concurrency.Locality.Primitive
/-! Calls may return fresh windows or restore their original formals.
    In either case every live byte view stays within the root grants. -/
namespace ViveProofs.Concurrency.Locality
open Vive.Core Reference Interleaving
open Vive.Core.Reference.Locality
open Schedule
variable {p : Checked} {q : CheckedProc} {s : Slots} {b : Bool → Addresses}

private theorem spot (h : access q i write) :
    ∃ t, q.decl.slots[i]? = some t ∧ t.ty.isByteView ∧ (!write || t.ty.isExclusiveView) := by
  cases at_ : q.decl.slots[i]? <;> simp_all [access]

private theorem limit (a : access q i w) (less : (!x || w)) : access q i x := by
  obtain ⟨t,hit,kind,writes⟩ := spot a
  cases x <;> cases w <;> simp_all [access]

theorem included : inside (footprint q s true) (footprint q s false) := by
  rintro r i ⟨j,v,a,held,place⟩
  exact ⟨j,v,limit a rfl,held,place⟩

structure Rule (p : Checked) (q : CheckedProc) (ins : Instr) : Prop where
  runs : instruction p q ins
  kept : stable p q ins
  views : ∀ i s, q.decl.slots[i]? = some s → s.ty.isByteView → accepts p q i s ins

variable (local_ : supports p)
include local_

theorem site {k : Nat} (found : q ∈ p.procs) (at_ : q.code[k]? = some ins) : Rule p q ins := by
  have ok := List.all_eq_true.mp local_ q found
  simp only [Bool.and_eq_true] at ok
  obtain ⟨room,rfl⟩ := Array.getElem?_eq_some_iff.mp at_
  refine ⟨Array.all_eq_true.mp ok.1.1.2 _ room,List.all_eq_true.mpr ?_,?_⟩
  · rintro ⟨s,i⟩ pair
    rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp ok.1.2 _ pair) with skipped | checked
    · exact Bool.or_eq_true_iff.mpr (.inl skipped)
    · exact Bool.or_eq_true_iff.mpr (.inr (Array.all_eq_true.mp checked _ room))
  · intro i s lookup byte
    have checked := List.all_eq_true.mp ok.2 (s,i) (List.mem_zipIdx_iff_getElem?.mpr lookup)
    simp only [byte,Bool.not_true,Bool.false_or] at checked
    exact Array.all_eq_true.mp checked _ room

private theorem kept (found : q ∈ p.procs) : q.code.all (stable p q) :=
  Array.all_eq_true.mpr fun i h => (site local_ found (getElem?_pos _ i h)).kept

theorem entry (known : q ∈ p.procs) (bound : Within b q s) : Within b q (entrySlots q s) := by
  intro j w v ok live
  by_cases prior : j < s.size
  · exact bound _ _ _ ok ((entrySlots_value prior).symm.trans live)
  have checks := List.all_eq_true.mp local_ q known
  simp only [Bool.and_eq_true] at checks
  rw [entry_vacant_locals ⟨rfl,checks.1.1.1⟩ s] at live
  simp only [CallInventory.value_eq_join,Array.getElem?_append_right (by omega : s.size ≤ j),
    Array.getElem?_replicate] at live
  split at live <;> contradiction

omit local_

private theorem allowedAt (rule : Rule p q ins) (a : access q i w) :
    ∃ t, t.ty.isByteView ∧ (!w || t.ty.isExclusiveView) ∧ accepts p q i t ins := by
  obtain ⟨t,hit,k,l⟩ := spot a
  exact ⟨t,k,l,rule.views i t hit k⟩

private theorem applyOp (rule : Rule p q (.step op y n)) (bound : Within b q s)
    (ran : runOp policy s m op = .ok out) : Within b q out.slots := by
  intro j w v ok live
  obtain ⟨t,k,l,a⟩ := allowedAt rule ok
  have same (h : s[j]! = some (.byteView v)) := bound j w v ok h
  have cleared (xs : List Nat) (h : (moveArgs s xs)[j]! = some (.byteView v)) : inside (covers v) (b w) := by
    rw [moveArgs_value] at h
    split at h <;> first | contradiction | exact same h
  simp only [accepts,k,Bool.not_true,Bool.false_or] at a
  split at a
  · rename_i win _ _ ins
    cases ins
    rcases window_outcome ran with rfl | ⟨old,child,read,cut,rfl⟩
    · exact same live
    by_cases dst : j = win.dst
    · subst j
      cases Slots.written live
      have permitted := limit (by simpa using a : access q win.source t.ty.isExclusiveView) l
      exact fun r i hit => bound _ _ _ permitted (readByteView_iff.mp read) r i (hit.inside cut)
    · exact same ((Slots.set_other (Ne.symm dst)).symm.trans live)
  · rename_i dst src _ _ ins
    cases ins
    by_cases dest : j = dst
    · subst j
      exact bound src _ _ (limit (by simpa using a) l) (Objects.reborrowed ran live)
    · obtain ⟨_,_,done⟩ := Result.bind_ok ran
      cases done
      exact same ((Slots.set_other (Ne.symm dest)).symm.trans live)
  · rename_i ids _ _ ins
    cases ins; cases ran; exact cleared ids live
  · rename_i i _ _ ins
    cases ins
    obtain ⟨_,_,done⟩ := Result.bind_ok ran
    cases done
    exact cleared [i] live
  · rename_i i _ _ ins
    cases ins; cases ran; exact cleared [i] live
  · rename_i _ _ _ _ _ _ ins
    cases ins; contradiction
  · exact same ((Slots.read_congr (primitive_kept a ran)).symm.trans live)

private theorem delegate {child : CheckedProc} (bound : Within b q s) (rule : Rule p q (.step (.call name ts xs ws) y n))
    (prep : prepareCall s xs ws = .ok (some (args,parents))) (found : p.procs.find? (·.decl.name == name) = some child) :
    Within b child args := by
  intro j w v ok live
  have room := Ownership.inFrame live
  have pos : j < xs.length := by simpa [prepare_size prep] using room
  have arg := getElem?_pos xs j pos
  have ready := rule.runs
  simp only [instruction,allowed,Checked.findProc?_eq,found,Option.any_some,Bool.and_eq_true] at ready
  obtain ⟨slot,hit,byte,less⟩ := spot ok
  have permit := List.all_eq_true.mp ready.2 (slot,j) (List.mem_zipIdx_iff_getElem?.mpr hit)
  simp only [byte,Bool.not_true,Bool.false_or,arg,Option.all_some] at permit
  obtain ⟨old,seen,cut⟩ := prepare_byte_view (n:=1) (child:=v) prep arg
    (by rw [getElem?_pos args j room,←getElem!_pos args j room,live])
    (fun u member _ => of_decide_eq_true (List.all_eq_true.mp ready.1 u member))
  have part : ByteOrigin.Within old v := by simpa [ByteView.extent_eq] using cut
  exact fun r i h => bound _ _ _ (limit permit less) seen r i (h.inside part)

include local_

private theorem returned {child : CheckedProc} (bound : Within b q s) (rule : Rule p q (.step (.call name ts xs ws) y n))
    (prep : prepareCall s xs ws = .ok (some (args,parents))) (found : p.procs.find? (·.decl.name == name) = some child)
    (path : History p policy child (entrySlots child args) pc out) (after : Within b child out) :
    Within b q (restoreArgs (moveArgs s xs) xs (restoreParents parents out)) := by
  intro i w v ok live
  obtain ⟨slot,byte,less,back⟩ := allowedAt rule ok
  simp only [accepts,byte,Bool.not_true,Bool.false_or,Checked.findProc?_eq,found,Option.any_some,Bool.or_eq_true] at back
  rcases back with saved | passed
  · have same : (restoreArgs (moveArgs s xs) xs (restoreParents parents out))[i]? = s[i]? := by
      apply Range.restore_preserves_slot
      intro j paired
      have stable_ := List.all_eq_true.mp saved (i,j) paired
      have pos : descriptor child j := by simpa [Checked.findProc?_eq,found] using stable_
      exact restore_formal prep (List.mem_zipIdx_iff_getElem?.mp paired)
        (descriptor_kept (fun _ a => kept local_ a) (List.mem_of_find?_eq_some found) pos path)
    exact bound _ _ _ ok ((Slots.read_congr same).symm.trans live)
  · rcases Hosted.restoredSource prep live with old | ⟨j,paired,vout⟩
    · exact bound _ _ _ ok old
    have grant := List.all_eq_true.mp passed (i,j) paired
    exact after j w v (limit (by simpa using grant) less) vout

private theorem history (path : History p policy q initial pc s) (known : q ∈ p.procs) (start : Within b q initial) :
    Within b q s := by
  induction path with
  | entry => exact start
  | jump _ _ ih | windowRefused _ _ _ ih => exact ih known start
  | op _ hit ran ih => exact applyOp (site local_ known hit) (ih known start) ran
  | call _ hit prep found child _ ih called =>
    have before := ih known start
    have rule := site local_ known hit
    have owns := List.mem_of_find?_eq_some found
    exact returned local_ before rule prep found child (called owns (entry local_ owns (delegate before rule prep found)))

private theorem stack (path : SavedPath p policy root initial q s ks) (known : root ∈ p.procs) (start : Within b root initial) :
    Within b q s := by
  induction path with
  | root => exact start
  | push outer prior hit prep found ih =>
    have member := outer.inProgram known
    exact entry local_ (List.mem_of_find?_eq_some found)
      (delegate (history local_ prior member ih) (site local_ member hit) prep found)

theorem current (path : Current p policy q (entrySlots q args) f ks) (known : q ∈ p.procs) :
    Within (footprint q args) f.proc f.slots := by
  obtain ⟨_,saved,prior⟩ := path
  exact history local_ prior (saved.inProgram known) (stack local_ saved known (entry local_ known .self))

end ViveProofs.Concurrency.Locality
