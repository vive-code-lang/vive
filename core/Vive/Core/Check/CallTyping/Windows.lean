-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.WindowSeparation

/-! A successful sweep establishes pairwise compatibility in source order. -/
namespace Vive.Core.WindowSeparation

private theorem Ends.join_before {x y : Ends} (ok : (x.join y).before window = true) :
    x.before window = true ∧ y.before window = true := by
  cases window with
  | none => cases ok
  | some w =>
    cases h : w.start with
    | lit k =>
      cases l : x.literal <;> cases r : y.literal <;> simp_all [join,before,h] <;> omega
    | reg k =>
      by_cases same : x.symbol = y.symbol <;> simp_all [join,before,h]

private theorem Ends.sound {a b : Option CallWindow} (ok : (ofWindow a).before b = true) :
    windowsApart a b = true := by
  cases a with
  | none => cases b with
    | none => cases ok
    | some b => cases k : b.start <;> simp [ofWindow,before,k] at ok
  | some a =>
    cases b with
    | none => cases ok
    | some b =>
      cases i : a.start <;> cases n : a.count <;> cases j : b.start <;>
        simp_all [ofWindow,before,windowsApart,windowBefore] <;> split at * <;> simp_all

private theorem add_fits {x : WindowEnds} {a b : Option CallWindow}
    (accepted : fits (addEnd x a) b = true) :
    fits x b = true ∧ windowsApart a b = true := by
  have empty_left {l r : Option CallWindow} (h : emptyWindow l) : windowsApart l r = true := by
    cases l <;> cases r <;> simp_all [emptyWindow, windowsApart]
  have empty_right {l r : Option CallWindow} (h : emptyWindow r) : windowsApart l r = true := by
    cases l <;> cases r <;> simp_all [emptyWindow, windowsApart]
  by_cases e : emptyWindow b
  · exact ⟨by simp [fits,e],empty_right e⟩
  by_cases f : emptyWindow a
  · exact ⟨by simpa [addEnd,f] using accepted,empty_left f⟩
  cases x with
  | none =>
    exact ⟨by simp [fits], Ends.sound (by simpa [fits,addEnd,e,f] using accepted)⟩
  | some x =>
    obtain ⟨left,right⟩ := Ends.join_before (show (x.join (Ends.ofWindow a)).before b = true by
      simpa [fits,addEnd,e,f] using accepted)
    exact ⟨by simp [fits,left], Ends.sound right⟩

private theorem WindowGroup.accept_add {g : WindowGroup} {a b : WindowActual}
    (old : g.accept a = true) (ok : (g.add a).accept b = true) :
    g.accept b = true ∧ a.compatible b = true := by
  cases g with
  | empty =>
    by_cases scalar : a.formal.isScalar
    · simp [add,accept,scalar] at ok
      simp [accept,WindowActual.compatible,scalar,ok]
    by_cases byte : a.formal.isByteView
    · have allowed : b.formal.isByteView && fits (if b.formal.byteCarrier == .bytes then
          (if a.formal.byteCarrier == .bytes then none else addEnd none a.window) else addEnd none a.window) b.window := by
        simpa [add,accept,scalar,byte] using ok
      obtain ⟨bView,proof⟩ := Bool.and_eq_true_iff.mp allowed
      refine ⟨rfl,?_⟩
      by_cases ra : a.formal.byteCarrier = .bytes <;> by_cases rb : b.formal.byteCarrier = .bytes
      · simp [WindowActual.compatible,ra,rb,byte,bView]
      all_goals
        have apart := (add_fits (x := none) (a := a.window) (b := b.window)
          (by simpa [ra,rb] using proof)).2
        simp [WindowActual.compatible,byte,bView,apart]
    · simp [add,accept,scalar,byte] at ok
  | scalars => simp_all [accept,add,WindowActual.compatible]
  | unique => cases old
  | views all exclusive =>
    by_cases ra : a.formal.byteCarrier = .bytes <;> by_cases rb : b.formal.byteCarrier = .bytes <;>
      simp only [add,accept,beq_iff_eq,ra,rb,ite_true,ite_false,Bool.and_eq_true] at old ok ⊢ <;>
      simp only [WindowActual.compatible,ra,rb,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] <;>
      first | exact ⟨ok,Or.inr ⟨old.1,ok.1,Or.inl ⟨ra,rb⟩⟩⟩ | grind [add_fits]

private theorem sweepConflict_sound {p : WindowIndex} {xs : List WindowActual}
    (ok : sweepConflict p xs = none) :
    xs.Pairwise (fun a b => a.compatible b = true) ∧
    ∀ b ∈ xs, (p.getD b.slot .empty).accept b = true := by
  induction xs generalizing p with
  | nil => simp
  | cons a rest ih =>
    have accepted : (p.getD a.slot .empty).accept a = true := by
      by_cases h : (p.getD a.slot .empty).accept a = true
      · exact h
      · simp [sweepConflict,h] at ok
    have tail : sweepConflict (p.insert a.slot ((p.getD a.slot .empty).add a)) rest = none := by
      simpa [sweepConflict,accepted] using ok
    obtain ⟨pairs,previous⟩ := ih tail
    have step {b} (member : b ∈ rest) :
        (p.getD b.slot .empty).accept b = true ∧ a.compatible b = true := by
      have earlier := previous b member
      by_cases same : a.slot = b.slot
      · simp only [same,Std.HashMap.getD_insert_self] at accepted earlier
        exact WindowGroup.accept_add accepted earlier
      · exact ⟨by simpa [Std.HashMap.getD_insert,same,Ne.symm same] using earlier,
          by simp [WindowActual.compatible,same]⟩
    exact ⟨List.pairwise_cons.mpr ⟨fun b m => (step m).2,pairs⟩,fun b m =>
      (List.mem_cons.mp m).elim (fun eq => eq ▸ accepted) (fun mem => (step mem).1)⟩

private theorem compatible_symmetric {a b : WindowActual} (h : a.compatible b = true) :
    b.compatible a = true := by
  cases aw : a.window <;> cases bw : b.window <;>
    simp only [WindowActual.compatible,aw,bw,windowsApart,Bool.or_eq_true,Bool.and_eq_true,
      bne_iff_ne,beq_iff_eq,decide_eq_true_eq] at *
    <;> grind

theorem separated {xs : List WindowActual} (ok : conflict xs = none) :
    xs.Pairwise (fun a b => a.compatible b = true) :=
  (List.mergeSort_perm xs _).pairwise (sweepConflict_sound ok).1 (fun h => compatible_symmetric h)

end Vive.Core.WindowSeparation
