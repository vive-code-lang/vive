-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Analysis.DifferenceSound
import Vive.Core.Difference.Plan
import Vive.Core.RangeHistory
import Vive.Core.CopyBytes.Writes

namespace Vive.Core.GapPlan
open Vive.Analysis.Difference (Action Facts Valid transfer_sound meet_right bound_sound)
open Reference

/-- Use the reference length observation for every admitted storage kind,
    including an octet slice with a nonzero starting offset. -/
def extent (s : Slots) (i : Nat) := (readLength s i).toOption.getD UInt64.size

private theorem extent_eq (same : t[i]? = s[i]?) : extent t i = extent s i := by
  simp [extent,readLength,liveAt,same]

def values (s : Slots) : Vive.Analysis.Difference.Values
  | .zero => 0 | .word i => Range.word s i | .extent i => extent s i

private theorem of_any {o : Option α} (h : o.any f = true) : ∃ x, o = some x ∧ f x = true := by
  cases o <;> simp_all

private def projected (b : Slice) (s : Slots) (x : Analysis.Difference.Value) :=
  if b.tracks x then values s x else 0

private theorem kept_values (b : Slice) {op : Op} (ok : Bool)
    (unchanged : ∀ xs, Range.writtenSlots ok op = some xs → ∀ i, i ∉ xs → t[i]? = s[i]?) :
    ∀ x, x.untouched (b.transfer op ok).writes = true → projected b t x = projected b s x := by
  intro x keep; unfold projected; split <;> try rfl
  rename_i tracked
  cases x with
  | zero => rfl
  | word i =>
    obtain ⟨xs,h,kept⟩ := of_any keep
    obtain ⟨writes,hw,rfl⟩ := Option.map_eq_some'.mp h
    apply Range.word_eq (unchanged writes hw i ?_)
    simp only [Slice.tracks] at tracked
    simpa [List.contains_iff_mem,tracked] using kept
  | extent i =>
    obtain ⟨xs,h,kept⟩ := of_any keep
    obtain ⟨writes,hw,rfl⟩ := Option.map_eq_some'.mp h
    apply extent_eq (unchanged writes hw i ?_)
    simp only [Slice.tracks] at tracked
    simpa [List.contains_iff_mem,tracked] using kept

private theorem word_after (w : UInt64) (ne : d ≠ i) :
    Range.word (s.set! d (some (.word w))) i = Range.word s i :=
  Range.word_eq (Range.set_other _ _ _ (by simpa using Ne.symm ne))

private theorem operation_valid (ran : runOp policy s m op = .ok out) :
    (operation out.ok op).Permits (values s) (values out.slots) := by
  cases op <;> try exact True.intro
  case len d v =>
    simp only [operation]; split <;> try exact True.intro
    rename_i checked
    have ne := bne_iff_ne.mp checked
    obtain ⟨n,read,done⟩ := Result.bind_ok ran; cases done
    change Range.word _ d ≤ extent _ v
    rw [extent_eq (Range.set_other (s := s) d _ v (by simpa using Ne.symm ne))]
    have len : readLength s v = .ok n := read
    simp only [extent,len,Except.toOption,Option.getD_some]
    exact Nat.le_trans (Range.set_word_le ..) (Nat.mod_le ..)
  case openWindow d src off count =>
    obtain ⟨parent,_,raw⟩ := Result.bind_ok ran
    obtain ⟨start,_,raw⟩ := Result.bind_ok raw
    obtain ⟨n,read,raw⟩ := Result.bind_ok raw
    by_cases outside : start.toNat + n.toNat > parent.length
    · simp only [ByteView.window,if_pos outside] at raw
      cases raw; cases count <;> exact True.intro
    · simp only [ByteView.window,if_neg outside] at raw
      cases raw
      let child : ByteView := {parent with start := if n.toNat == 0 then parent.start else parent.start + start.toNat, length := n.toNat}
      have length : n.toNat ≤ extent (s.set! d (some (.byteView child))) d := by
        by_cases inside : d < s.size
        · simp [extent,readLength,liveAt,Array.set!_eq_setIfInBounds,Array.getElem?_setIfInBounds_self_of_lt inside,child,Except.toOption,bind,Except.bind,pure,Except.pure]
        · simpa [extent,readLength,liveAt,Array.set!_eq_setIfInBounds,Array.getElem?_setIfInBounds_self,inside,Except.toOption,bind,Except.bind,pure,Except.pure] using Nat.le_of_lt (UInt64.toNat_lt n)
      cases count with
      | lit k =>
        change Except.ok k = _ at read
        cases read
        simpa only [operation,if_true,Action.Permits,values,Nat.zero_add] using length
      | reg i =>
        by_cases apart : d = i
        · simp [operation,apart,Action.Permits]
        · simp only [operation,Bool.true_and,bne_iff_ne.mpr apart,if_true,Action.Permits,values,Nat.add_zero]
          rw [Range.word_eq (Range.set_other (s := s) d _ i (by simpa using Ne.symm apart)),Range.seen read]
          exact length
  case set d a =>
    cases a with
    | lit k =>
      simp only [operation]; split <;> try exact True.intro
      rename_i checked
      have := beq_iff_eq.mp checked
      subst k
      obtain ⟨v,read,done⟩ := Result.bind_ok ran
      change Except.ok 0 = _ at read; cases read; cases done
      exact by simpa [values,Action.Permits] using (Range.set_word_le (s := s) d 0)
    | reg src =>
      simp only [operation]; split <;> try exact True.intro
      rename_i checked
      have ne := bne_iff_ne.mp checked
      obtain ⟨v,read,done⟩ := Result.bind_ok ran; cases done
      exact ⟨by simpa [values,Range.seen read] using Range.set_word_le (s := s) d v,word_after _ ne⟩
  case bin fn d a b =>
    cases fn <;> cases a <;> cases b <;> try exact True.intro
    all_goals simp only [operation]
    case add.reg.lit src k =>
      obtain ⟨v,read,more⟩ := Result.bind_ok ran
      obtain ⟨c,lit,done⟩ := Result.bind_ok more
      change Except.ok k = _ at lit; cases lit; cases done
      change Range.word _ d ≤ Range.word s src + k.toNat
      rw [Range.seen read]; exact Nat.le_trans (Range.set_word_le ..) (Nat.mod_le ..)
    case add.lit.reg k src =>
      obtain ⟨c,lit,more⟩ := Result.bind_ok ran
      obtain ⟨v,read,done⟩ := Result.bind_ok more
      change Except.ok k = _ at lit; cases lit; cases done
      change Range.word _ d ≤ Range.word s src + k.toNat
      rw [Range.seen read,Nat.add_comm]; exact Nat.le_trans (Range.set_word_le ..) (Nat.mod_le ..)
    case sub.reg.lit src k =>
      obtain ⟨v,read,more⟩ := Result.bind_ok ran
      obtain ⟨c,lit,done⟩ := Result.bind_ok more
      change Except.ok k = _ at lit; cases lit; cases done
      intro fits
      change k.toNat ≤ Range.word s src at fits
      rw [Range.seen read] at fits
      refine ⟨?_,fun ne => word_after _ ne⟩
      have diff := Range.set_word_le (s := s) d ((.sub : Bin).eval v k)
      change _ ≤ (v-k).toNat at diff
      rw [UInt64.toNat_sub_of_le v k (UInt64.le_iff_toNat_le.mpr fits)] at diff
      change Range.word (s.set! d (some (.word ((.sub : Bin).eval v k)))) d + k.toNat ≤ Range.word s src
      rw [Range.seen read]; omega
    case sub.reg.reg hi lo =>
      split <;> try exact True.intro
      rename_i checked
      have ⟨dl,dh⟩ := Bool.and_eq_true_iff.mp checked
      obtain ⟨h,rh,more⟩ := Result.bind_ok ran
      obtain ⟨l,rl,done⟩ := Result.bind_ok more; cases done
      intro ordered
      simp only [values,Range.seen rh,Range.seen rl] at ordered
      change Range.word _ d + Range.word _ lo ≤ Range.word _ hi
      rw [word_after _ (bne_iff_ne.mp dl),word_after _ (bne_iff_ne.mp dh),Range.seen rh,Range.seen rl]
      have diff := Range.set_word_le (s := s) d ((.sub : Bin).eval h l)
      change _ ≤ (h-l).toNat at diff
      rw [UInt64.toNat_sub_of_le h l (UInt64.le_iff_toNat_le.mpr ordered)] at diff
      dsimp only; omega
  case cmp fn a b =>
    obtain ⟨same,x,y,rx,ry,result⟩ := Range.cmp_values ran
    cases a <;> cases b <;> try exact True.intro
    all_goals simp only [operation]
    case reg.reg => simpa [Action.Permits,values,same,Range.seen rx,Range.seen ry,result] using fn.edge_sound x y
    case reg.lit _ k =>
      change Except.ok k = _ at ry; cases ry
      simpa [Action.Permits,values,same,Range.seen rx,result] using IR.WordRelation.lower_sound (fn.edge_sound x y)
    case lit.reg k _ =>
      change Except.ok k = _ at rx; cases rx
      simpa [Action.Permits,values,same,Range.seen ry,result] using IR.WordRelation.lower_sound (IR.WordRelation.flip_sound (fn.edge_sound x y))

private theorem action_valid (b : Slice) (ran : runOp policy s m op = .ok out) :
    (b.transfer op out.ok).action.Permits (projected b s) (projected b out.slots) := by
  have ordinary := operation_valid ran
  simp only [Slice.transfer]; split <;> try exact True.intro
  rename_i tracked
  cases h : operation out.ok op <;> simp_all [Action.operands,Action.Permits,projected]

private theorem call_valid (b : Slice) (valid : Valid (projected b s) f)
    (same : ∀ i, i ∉ args → t[i]? = s[i]?) :
    Valid (projected b t) ((b.transfer (.call name types args windows) ok).apply f) :=
  transfer_sound rfl rfl valid (kept_values b ok (by intro xs h; cases h; exact same)) True.intro

private theorem exit_mem (b : Slice) (op : Op) (yes no : Nat) (ok : Bool) :
    (if ok then yes else no,b.transfer op ok) ∈ b.exits op yes no := by
  by_cases eq : (yes == no && b.transfer op true == b.transfer op false) = true
  · rw [Slice.exits,if_pos eq]
    obtain ⟨dst,edge⟩ := Bool.and_eq_true_iff.mp eq
    cases ok <;> simp [beq_iff_eq.mp dst,beq_iff_eq.mp edge]
  · rw [Slice.exits,if_neg eq]; cases ok <;> simp

private theorem edge_valid (b : Slice) (valid : Valid (projected b s) f)
    (step : Reference.RawStep p policy pc s dst t) :
    ∃ out, (dst,out) ∈ propagate (b.project p) pc f ∧ Valid (projected b t) out := by
  cases step with
  | jump atPC => exact ⟨f,by simp [propagate,Slice.project,Array.getElem?_map,atPC,Analysis.Difference.Transfer.apply,Analysis.Difference.Facts.kill],valid⟩
  | @op m instr out yes no atPC ran =>
    refine ⟨(b.transfer instr out.ok).apply f,?_,transfer_sound rfl rfl valid (kept_values b out.ok (fun xs h => Range.reference_writes ran h)) (action_valid b ran)⟩
    simp only [propagate,Slice.project,Array.getElem?_map,atPC,Option.map_some,Option.getD_some]
    exact List.mem_map.mpr ⟨_,exit_mem b instr yes no out.ok,rfl⟩
  | @windowRefused _ name types args w ws yes atPC =>
    refine ⟨(b.transfer (.call name types args (w :: ws)) false).apply f,?_,call_valid b valid (fun _ _ => rfl)⟩
    simp only [propagate,Slice.project,Array.getElem?_map,atPC,Option.map_some,Option.getD_some]
    exact List.mem_map.mpr ⟨_,exit_mem b _ yes dst false,rfl⟩
  | @call yes no args name types windows atPC ok returned =>
    refine ⟨(b.transfer (.call name types args windows) ok).apply f,?_,call_valid b valid (Range.call_other _ returned args)⟩
    simp only [propagate,Slice.project,Array.getElem?_map,atPC,Option.map_some,Option.getD_some]
    exact List.mem_map.mpr ⟨_,exit_mem b _ yes no ok,rfl⟩

theorem Plan.gap_sound (plan : Plan p) (trace : History prog policy p start pc s)
    (admit : plan.proveGap pc high low width = true) :
    values s low + width ≤ values s high := by
  obtain ⟨cert,_,conditions⟩ := List.any_eq_true.mp admit
  obtain ⟨⟨lo,hi⟩,found⟩ := (Bool.and_eq_true_iff.mp conditions).imp_left Bool.and_eq_true_iff.mp
  obtain ⟨facts,hf,hit⟩ := of_any found
  have init : Valid (projected cert.basis start) {} := ⟨by simp,by simp⟩
  obtain ⟨f,atPC,valid⟩ := Analysis.closed_facts_on_visit cert.closed init
    (fun eq v => beq_iff_eq.mp eq ▸ meet_right rfl v) (fun h e => edge_valid cert.basis h e) (Range.history_visit trace)
  change cert.table[pc]?.join = some f at atPC
  rw [atPC] at hf; cases hf
  obtain ⟨n,hn,fit⟩ := of_any hit
  have h := bound_sound rfl valid hn
  simp only [projected,lo,hi,if_true] at h
  have := of_decide_eq_true fit
  omega

theorem Plan.byte_fits {layout : ByteLayout} (plan : Plan proc) (reach : Reachable prog policy root args initial proc pc s)
    (admit : plan.proves (.indexed pc owner index layout.bytes) = true)
    (view : liveAt s owner = .ok (.byteView bytes)) (read : readArg s index = .ok v) :
    v.toNat + layout.bytes ≤ bytes.length := by
  obtain ⟨_,trace⟩ := reach.history
  cases index with
  | lit k =>
    cases read
    simpa [values,extent,readLength,view,Except.toOption,bind,Except.bind,pure,Except.pure] using
      plan.gap_sound trace (show plan.proveGap pc (.extent owner) .zero (v.toNat + layout.bytes) = true from admit)
  | reg i =>
    simpa [values,Range.seen read,extent,readLength,view,Except.toOption,bind,Except.bind,pure,Except.pure] using
      plan.gap_sound trace (show plan.proveGap pc (.extent owner) (.word i) layout.bytes = true from admit)

theorem Plan.octet_fits {layout : ByteLayout} (plan : Plan proc) (reach : Reachable prog policy root args initial proc pc s)
    (admit : plan.proveGap pc (.extent owner) (.word index) layout.bytes = true)
    (view : liveAt s owner = .ok (.slice cells first stop)) (read : readArg s (.reg index) = .ok v) :
    v.toNat + layout.bytes ≤ stop - first := by
  obtain ⟨_,trace⟩ := reach.history
  simpa [values,Range.seen read,extent,readLength,view,Except.toOption,bind,Except.bind,pure,Except.pure]
    using plan.gap_sound trace admit

theorem Plan.words_fit (plan : Plan proc) (trace : History prog policy proc start pc s)
    (admit : plan.proveGap pc (.extent owner) (.word index) 1 = true)
    (words : readWords s owner = .ok xs) (read : readArg s (.reg index) = .ok v) : v.toNat < xs.size := by
  have bound := plan.gap_sound trace admit
  have length : extent s owner = xs.size := by
    cases found : liveAt s owner with
    | error => simp [readWords,found,bind,Except.bind] at words
    | ok value =>
      cases value <;> simp [extent,readLength,readWords,found,bind,Except.bind,pure,Except.pure,Except.toOption] at words ⊢
      all_goals try (subst xs; simp [Array.toSubarray,Subarray.size])
      case reference r =>
        cases r <;> simp [bind,Except.bind,pure,Except.pure] at words ⊢
        subst xs; simp [Array.toSubarray,Subarray.size]
  simpa [values,Range.seen read,length] using bound

theorem Plan.reference_load {layout : ByteLayout} (p : Plan proc)
    (reach : Reachable prog policy root args initial proc pc s)
    (admit : p.proves (.indexed pc owner index layout.bytes) = true)
    (view : liveAt s owner = .ok (.byteView bytes)) (read : readArg s index = .ok v) :
    runOp policy s m (.byteLoad dst owner index layout) =
      .ok ⟨true,s.set! dst (some (.word (bytes.wordAt m v.toNat layout))),m⟩ := by
  have get : readByteView s owner = .ok bytes := by simp [readByteView,view,bind,Except.bind,pure,Except.pure]
  simp [runOp,get,read,Nat.not_lt.mpr (p.byte_fits reach admit view read),bind,Except.bind,pure,Except.pure]

theorem Plan.reference_store {layout : ByteLayout} (plan : Plan proc)
    (reach : Reachable prog policy root args initial proc pc s)
    (hit : plan.proves (.indexed pc owner index layout.bytes) = true) (live : liveAt s owner = .ok (.byteView bytes))
    (read : readArg s index = .ok k) (value : readArg s arg = .ok w) (fits : w ≤ layout.maxValue) :
    runOp policy s m (.byteStore owner index arg layout) =
      .ok ⟨true,s,{m with regions := m.regions.set! bytes.region (CopyBytes.writeBytes m.regions[bytes.region]!
        (bytes.start+k.toNat) (fun lane => (w >>> (layout.shiftAt lane).toUInt64).toUInt8) layout.bytes)}⟩ := by
  have get : readByteView s owner = .ok bytes := by simp [readByteView,live,bind,Except.bind,pure,Except.pure]
  simp only [runOp,get,read,value,bind,Except.bind,
    decide_eq_false (Nat.not_lt.mpr (plan.byte_fits reach hit live read)),decide_eq_false (UInt64.not_lt.mpr fits),
    Bool.false_or,Bool.false_eq_true,if_false]
  cases layout <;> simp [CopyBytes.writeBytes,ByteLayout.bytes,Std.Range.forIn_eq_forIn_range',List.range',Id.run,
    bind,pure,Except.pure,Except.bind]

/-- A value wider than the element still refuses with the exact incoming memory. -/
theorem Plan.oversized_store {layout : ByteLayout} (p : Plan proc)
    (reach : Reachable prog policy root args initial proc pc s)
    (admit : p.proves (.indexed pc owner index layout.bytes) = true)
    (view : liveAt s owner = .ok (.byteView bytes)) (read : readArg s index = .ok v)
    (value : readArg s a = .ok w) (large : w > layout.maxValue) :
    runOp policy s m (.byteStore owner index a layout) = .ok ⟨false,s,m⟩ := by
  have get : readByteView s owner = .ok bytes := by simp [readByteView,view,bind,Except.bind,pure,Except.pure]
  simp [runOp,get,read,value,Nat.not_lt.mpr (p.byte_fits reach admit view read),large,bind,Except.bind,pure,Except.pure]

end Vive.Core.GapPlan
