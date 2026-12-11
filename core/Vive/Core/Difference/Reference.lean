-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Analysis.Flow
import Vive.Core.RangeReference
import Vive.Core.ReferenceHistory
import Vive.Analysis.DifferenceSound
import Vive.Core.Difference.Certificate
import Vive.Core.Range.Observations
import Vive.Core.CopyBytes.Access

namespace Vive.Core.GapPlan
open Vive.Analysis.Difference (Action Facts Valid transfer_sound covered_valid bound_sound)
open Reference

/-- Use the reference length observation for every admitted storage kind,
    including an octet slice with a nonzero starting offset. -/
def extent (s : Slots) (i : Nat) := (readLength s i).toOption.getD UInt64.size

private theorem extent_eq (same : t[i]? = s[i]?) : extent t i = extent s i := by
  simp [extent,readLength,liveAt,same]

open Analysis.Difference (Value Values rename_sound)

def values (s : Slots) : Values
  | .zero => 0 | .extent i => extent s i
  | .word i | .version i _ | .result i => Range.word s i

/-- Inactive SSA definitions retain their historical values. Active names
    denote the current executable homes, including after a join/backedge. -/
private def observe (names : Names) (s : Slots) (old : Values) : Values
  | .zero => 0 | .extent i => extent s i | .result i => Range.word s i
  | v@(.word i) | v@(.version i _) => if v == key names i then Range.word s i else old v

private def intermediate (prior : Values) (t : Slots) : Values
  | .zero => 0 | .extent i => extent t i | .result i => Range.word t i
  | v => prior v

@[simp] private theorem observe_key : observe n s old (key n i) = Range.word s i := by
  cases h : n.stamp? i <;> simp [observe,key,h]

@[simp] private theorem intermediate_key : intermediate before t (key n i) = before (key n i) := by
  cases h : n.stamp? i <;> simp [intermediate,key,h]

private theorem of_any {o : Option α} (h : o.any f = true) : ∃ x, o = some x ∧ f x = true := by
  cases o <;> simp_all

private theorem kept_values (b : Slice) {op : Op} (ok : Bool)
    (unchanged : ∀ xs, Range.writtenSlots ok op = some xs → ∀ i, i ∉ xs → t[i]? = s[i]?) :
    ∀ x, x.untouched (b.transfer pc dst op ok).effect.writes = true →
      intermediate (observe (b.atPC pc) s old) t x = observe (b.atPC pc) s old x := by
  intro x keep
  cases x <;> try rfl
  all_goals
    cases hw : Range.writtenSlots ok op with
    | none => simp [Analysis.Difference.Value.untouched,Slice.transfer,hw] at keep
    | some xs =>
      first | apply extent_eq | apply Range.word_eq
      apply unchanged xs hw _
      intro hi
      simp [Analysis.Difference.Value.untouched,Slice.transfer,hw,List.contains_iff_mem,
        List.mem_flatMap,hi] at keep

private theorem operation_valid (names : Names) (old : Values) (ran : runOp policy s m op = .ok out) :
    (operation names out.ok op).Permits (observe names s old) (intermediate (observe names s old) out.slots) := by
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
  case openWindow window =>
    obtain ⟨d,src,off,count,series⟩ := window
    obtain ⟨parent,_,raw⟩ := Result.bind_ok ran
    obtain ⟨n,read,raw⟩ := Result.bind_ok raw
    obtain ⟨selected,_,raw⟩ := Result.bind_ok raw
    rcases selected with _ | start
    · cases raw; cases count <;> exact True.intro
    dsimp only [Option.bind] at raw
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
        simpa only [operation,if_true,Action.Permits,intermediate,Nat.zero_add] using length
      | reg i =>
          simpa only [operation,if_true,Action.Permits,intermediate_key,observe_key,Range.seen read] using length
  case set d a =>
    cases a with
    | lit k =>
      simp only [operation]; split <;> try exact True.intro
      rename_i checked
      have := beq_iff_eq.mp checked
      subst k
      obtain ⟨v,read,done⟩ := Result.bind_ok ran
      change Except.ok 0 = _ at read; cases read; cases done
      exact by simpa [intermediate,Action.Permits] using (Range.set_word_le (s := s) d 0)
    | reg src =>
      obtain ⟨v,read,done⟩ := Result.bind_ok ran; cases done
      exact ⟨by simpa [intermediate,Range.seen read] using (Range.set_word_le (s := s) d v),by simp⟩
  case bin fn d a b =>
    cases fn <;> cases a <;> cases b <;> try exact True.intro
    all_goals simp only [operation]
    case add.reg.lit src k =>
      obtain ⟨v,read,more⟩ := Result.bind_ok ran
      obtain ⟨c,lit,done⟩ := Result.bind_ok more
      change Except.ok k = _ at lit; cases lit; cases done
      simp only [Action.Permits,intermediate,observe_key]
      change Range.word _ d ≤ Range.word s src + k.toNat
      rw [Range.seen read]; exact Nat.le_trans (Range.set_word_le ..) (Nat.mod_le ..)
    case add.lit.reg k src =>
      obtain ⟨c,lit,more⟩ := Result.bind_ok ran
      obtain ⟨v,read,done⟩ := Result.bind_ok more
      change Except.ok k = _ at lit; cases lit; cases done
      simp only [Action.Permits,intermediate,observe_key]
      change Range.word _ d ≤ Range.word s src + k.toNat
      rw [Range.seen read,Nat.add_comm]; exact Nat.le_trans (Range.set_word_le ..) (Nat.mod_le ..)
    case sub.reg.lit src k =>
      obtain ⟨v,read,more⟩ := Result.bind_ok ran
      obtain ⟨c,lit,done⟩ := Result.bind_ok more
      change Except.ok k = _ at lit; cases lit; cases done
      intro fits
      simp only [observe_key] at fits
      rw [Range.seen read] at fits
      refine ⟨?_,fun _ => by simp⟩
      have diff := Range.set_word_le (s := s) d ((.sub : Bin).eval v k)
      change _ ≤ (v-k).toNat at diff
      rw [UInt64.toNat_sub_of_le v k (UInt64.le_iff_toNat_le.mpr fits)] at diff
      rw [observe_key]
      change Range.word (s.set! d (some (.word ((.sub : Bin).eval v k)))) d + k.toNat ≤ Range.word s src
      rw [Range.seen read]; omega
    case sub.reg.reg hi lo =>
      obtain ⟨h,rh,more⟩ := Result.bind_ok ran
      obtain ⟨l,rl,done⟩ := Result.bind_ok more; cases done
      intro ordered
      simp only [observe_key,Range.seen rh,Range.seen rl] at ordered
      rw [intermediate_key,intermediate_key,observe_key,observe_key,Range.seen rh,Range.seen rl]
      change Range.word (s.set! d (some (.word ((.sub : Bin).eval h l)))) d + l.toNat ≤ h.toNat
      have diff := Range.set_word_le (s := s) d ((.sub : Bin).eval h l)
      change _ ≤ (h-l).toNat at diff
      rw [UInt64.toNat_sub_of_le h l (UInt64.le_iff_toNat_le.mpr ordered)] at diff
      omega
  case cmp fn a b =>
    obtain ⟨same,x,y,rx,ry,result⟩ := Range.cmp_values ran
    cases a <;> cases b <;> try exact True.intro
    all_goals simp only [operation]
    case reg.reg => simpa only [Action.Permits,intermediate_key,observe_key,Range.seen rx,Range.seen ry,result] using fn.edge_sound x y
    case reg.lit _ k =>
      change Except.ok k = _ at ry; cases ry
      simp only [Action.Permits,intermediate_key,observe_key,Range.seen rx,result]
      simpa [intermediate] using IR.WordRelation.lower_sound (fn.edge_sound x y)
    case lit.reg k _ =>
      change Except.ok k = _ at rx; cases rx
      simp only [Action.Permits,intermediate_key,observe_key,Range.seen ry,result]
      simpa [intermediate] using IR.WordRelation.lower_sound (IR.WordRelation.flip_sound (fn.edge_sound x y))

private theorem stable_name (t : EdgeTransfer) (h : t.stable x = true) :
    t.rename x = some x := by
  cases x with
  | zero | extent => rfl
  | result => contradiction
  | word i | version i _ =>
    simp only [EdgeTransfer.stable, Bool.and_eq_true, Bool.not_eq_true, beq_iff_eq] at h
    have same : key t.before i = key t.after i := by simp [key, Names.stamp?, h.1.2, h.2]
    simp [EdgeTransfer.rename, EdgeTransfer.renameWord, h.1.1, same] <;> split <;> simp_all

private theorem filterMap_self {xs : List α} {test : α → Bool} {f : α → Option α}
    (all : xs.all test = true) (keeps : ∀ x, test x = true → f x = some x) : xs.filterMap f = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.all_cons, Bool.and_eq_true] at all
    simp [keeps x all.1, ih all.2]

/-- Reusing the row gives exactly the result of parallel renaming. -/
theorem EdgeTransfer.apply_eq (t : EdgeTransfer) (f : Facts) :
    t.apply f = (t.effect.apply f).rename t.rename := by
  unfold EdgeTransfer.apply
  dsimp only
  split
  · rename_i same
    rcases Bool.and_eq_true_iff.mp same with ⟨gs,ds⟩
    symm
    unfold Facts.rename
    congr 1
    · apply filterMap_self gs
      intro g h
      rcases Bool.and_eq_true_iff.mp h with ⟨a,b⟩
      simp [stable_name t a, stable_name t b]
    · apply filterMap_self ds
      intro d h
      rcases (Bool.and_eq_true_iff.mp h).imp_left Bool.and_eq_true_iff.mp with ⟨⟨r,a⟩,b⟩
      simp [stable_name t r, stable_name t a, stable_name t b]
  · rfl

private theorem rename_valid (before after : Names) (effect : Analysis.Difference.Transfer) (writes : Option (List Nat))
    (unchanged : ∀ xs, writes = some xs → ∀ i, i ∉ xs → t[i]? = s[i]?) :
    let edge := (⟨effect,writes,before,after⟩ : EdgeTransfer)
    let pre := observe before s old
    let mid := intermediate pre t
    ∀ x y, edge.rename x = some y → observe after t mid y = mid x := by
  dsimp only
  intro x y h
  have transport (i : Nat) (v : Analysis.Difference.Value) (hv : v = .word i ∨ (∃ n, v = .version i n) ∨ v = .result i)
      (h : ((⟨effect,writes,before,after⟩ : EdgeTransfer)).renameWord i v = some y) :
      observe after t (intermediate (observe before s old) t) y =
        intermediate (observe before s old) t v := by
    let edge := (⟨effect,writes,before,after⟩ : EdgeTransfer)
    let src := if edge.wrote i then Analysis.Difference.Value.result i else key before i
    change (if v == src then some (key after i) else
      if v == key after i || v == .result i then none else some v) = some y at h
    by_cases same : v = src
    · simp [same] at h
      subst y; rw [same,observe_key]
      by_cases changed : edge.wrote i = true
      · simp [src,changed,intermediate]
      · obtain ⟨xs,hw,miss⟩ : ∃ xs, writes = some xs ∧ i ∉ xs := by
          cases hw : writes <;> simp_all [edge,EdgeTransfer.wrote,List.contains_iff_mem]
        simpa [src,changed,intermediate_key,observe_key] using Range.word_eq (unchanged xs hw i miss)
    · simp only [beq_eq_false_iff_ne.mpr same,Bool.false_eq_true,if_false] at h
      split at h <;> try contradiction
      rename_i different; have sameY := Option.some.inj h; subst y
      have ne : v ≠ key after i ∧ v ≠ .result i := by simpa using different
      rcases hv with rfl | ⟨n,rfl⟩ | rfl <;> simp_all [observe]
  cases x with
  | zero | extent => cases h; rfl
  | word i => exact transport i _ (Or.inl rfl) h
  | version i n => exact transport i _ (Or.inr (Or.inl ⟨n,rfl⟩)) h
  | result i => exact transport i _ (Or.inr (Or.inr rfl)) h

private theorem step_valid (b : Slice) (valid : Valid (observe (b.atPC pc) s old) f)
    (unchanged : ∀ xs, Range.writtenSlots ok op = some xs → ∀ i, i ∉ xs → t[i]? = s[i]?)
    (act : (operation (b.atPC pc) ok op).Permits (observe (b.atPC pc) s old)
      (intermediate (observe (b.atPC pc) s old) t)) :
    ∃ history, Valid (observe (b.atPC dst) t history) ((b.transfer pc dst op ok).apply f) := by
  rw [EdgeTransfer.apply_eq]
  refine ⟨intermediate (observe (b.atPC pc) s old) t,rename_sound ?_ (rename_valid _ _ _ _ unchanged)⟩
  apply transfer_sound rfl rfl valid (kept_values b ok unchanged)
  simp only [Slice.transfer]; split <;> first | exact act | exact True.intro

private theorem exit_mem (b : Slice) (op : Op) (yes no : Nat) (ok : Bool) :
    let dst := if ok then yes else no
    (dst,b.transfer pc dst op ok) ∈ b.exits pc op yes no := by
  cases ok <;> simp only [Bool.false_eq_true,if_false,if_true,Slice.exits]
  all_goals split
  all_goals first | simp | skip
  rename_i merged
  obtain ⟨⟨same,e⟩,w⟩ := (Bool.and_eq_true_iff.mp merged).imp_left Bool.and_eq_true_iff.mp
  subst_vars
  have eq := beq_iff_eq.mp same
  subst no
  simp_all [Slice.transfer,EdgeTransfer.mk.injEq]

private theorem edge_valid (b : Slice) (valid : ∃ old, Valid (observe (b.atPC pc) s old) f)
    (step : Reference.RawStep p policy pc s dst t) :
    ∃ out, (dst,out) ∈ propagate (b.project p) pc f ∧ ∃ old, Valid (observe (b.atPC dst) t old) out := by
  obtain ⟨history,h⟩ := valid
  cases step with
  | jump atPC =>
    let pre := observe (b.atPC pc) s history
    let mid := intermediate pre s
    refine ⟨(b.jump pc dst).apply f,?_,mid,?_⟩
    · simp [propagate,Slice.project,Array.getElem?_mapIdx,atPC]
    · rw [EdgeTransfer.apply_eq]
      refine rename_sound ?_ (rename_valid _ _ _ _ (by intros; rfl))
      exact transfer_sound rfl rfl h (fun x _ => by cases x <;> rfl) True.intro
  | @op m instr out yes no atPC ran =>
    let dst := if out.ok then yes else no
    refine ⟨(b.transfer pc dst instr out.ok).apply f,?_,step_valid b h
      (fun xs hw => Range.reference_writes ran hw) (operation_valid _ history ran)⟩
    simp only [propagate,Slice.project,Array.getElem?_mapIdx,atPC,Option.map_some,Option.getD_some]
    exact List.mem_map.mpr ⟨_,exit_mem b _ _ _ _,rfl⟩
  | @scheduled instr yes no ok _ atPC event =>
    refine ⟨(b.transfer pc _ instr ok).apply f,?_,step_valid b h ?_ ?_⟩
    · simp only [propagate,Slice.project,Array.getElem?_mapIdx,atPC,Option.map_some,Option.getD_some]
      exact List.mem_map.mpr ⟨_,exit_mem b _ yes no ok,rfl⟩
    · intro _ writes; cases event <;> contradiction
    · cases event <;> trivial
  | @denied instr yes _ atPC why =>
    refine ⟨(b.transfer pc dst instr false).apply f,?_,step_valid b h (by intro; simp) ?_⟩
    · simp only [propagate,Slice.project,Array.getElem?_mapIdx,atPC,Option.map_some,Option.getD_some]
      exact List.mem_map.mpr ⟨_,exit_mem b _ yes dst false,rfl⟩
    · cases why <;> trivial
  | @windowRefused _ name types args w ws yes atPC =>
    refine ⟨(b.transfer pc dst (.call name types args (w :: ws)) false).apply f,?_,
      step_valid b h (by intro; simp) True.intro⟩
    simp only [propagate,Slice.project,Array.getElem?_mapIdx,atPC,Option.map_some,Option.getD_some]
    exact List.mem_map.mpr ⟨_,exit_mem b _ yes dst false,rfl⟩
  | @call yes no args name types windows atPC ok returned =>
    let dst := if ok then yes else no
    refine ⟨(b.transfer pc dst (.call name types args windows) ok).apply f,?_,
      step_valid b h (fun xs hw => by cases hw; exact Range.call_other _ returned args) True.intro⟩
    simp only [propagate,Slice.project,Array.getElem?_mapIdx,atPC,Option.map_some,Option.getD_some]
    exact List.mem_map.mpr ⟨_,exit_mem b _ _ _ _,rfl⟩

theorem Plan.gap_on_visit (plan : Plan p) (trace : Analysis.Visit (RawStep p policy) start pc s)
    (admit : plan.proveGap pc high low width = true) :
    values s low + width ≤ values s high := by
  obtain ⟨cert,conditions⟩ := plan.witness admit
  obtain ⟨n,found,fit⟩ := of_any conditions
  unfold Certificate.width? at found
  split at found <;> try contradiction
  rename_i tracked
  obtain ⟨lo,hi⟩ := Bool.and_eq_true_iff.mp tracked
  obtain ⟨facts,hf,hn⟩ := Option.bind_eq_some.mp found
  let holds := fun pc f s => ∃ old, Valid (observe (cert.basis.atPC pc) s old) f
  have init : holds 0 {} start := ⟨fun _ => 0,by constructor <;> simp⟩
  obtain ⟨f,atPC,old,valid⟩ := Analysis.closedBy_facts_at_visit (meaning := holds) cert.closed init
    (fun eq ⟨env,v⟩ => ⟨env,covered_valid rfl v eq⟩)
    (fun h e => edge_valid cert.basis h e) trace
  rw [cert.states.lookup atPC] at hf; cases hf
  have bound := bound_sound rfl valid hn
  have resolve (v : Analysis.Difference.Value) (tracked : cert.basis.tracks v = true) :
      observe (cert.basis.atPC pc) s old (atNames (cert.basis.atPC pc) v) = values s v := by
    cases v <;> first | exact observe_key | rfl | simp [Slice.tracks] at tracked
  rw [resolve _ lo, resolve _ hi] at bound
  have := of_decide_eq_true fit
  omega

theorem Plan.gap_sound (plan : Plan p) (trace : History prog policy p start pc s)
    (admit : plan.proveGap pc high low width = true) :
    values s low + width ≤ values s high :=
  plan.gap_on_visit trace.toRaw admit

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
  exact EqualFields.run_field get read (p.byte_fits reach admit view read)

theorem Plan.reference_store {layout : ByteLayout} (plan : Plan proc)
    (reach : Reachable prog policy root args initial proc pc s)
    (hit : plan.proves (.indexed pc owner index layout.bytes) = true) (live : liveAt s owner = .ok (.byteView bytes))
    (read : readArg s index = .ok k) (value : readArg s arg = .ok w) (fits : w ≤ layout.maxValue)
    (external : bytes.external) :
    runOp policy s m (.byteStore owner index arg layout) =
      .ok ⟨true,s,RepeatedStores.writeField bytes m k.toNat w layout⟩ := by
  have get : readByteView s owner = .ok bytes := by simp [readByteView,live,bind,Except.bind,pure,Except.pure]
  exact RepeatedStores.run_store_field get read value (plan.byte_fits reach hit live read) fits external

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
