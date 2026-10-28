import Vive.Values.StoredWordPlan
import Vive.Values.RangeHistory
import Vive.Values.CopyBytes.Writes

namespace Vive.Values.StoredWord
open Reference

private def Valid (slot cap : Nat) (s : Slots) := Range.word s slot ≤ cap

private theorem top_valid : Valid j top s :=
  Nat.le_of_lt (UInt64.toNat_lt _)

private theorem preserve_sound (h : Valid j cap s)
    (effects : ((⟨j,j,j⟩ : Range.Rule).effect ok op).permits
      (Range.project ⟨j,j,j⟩ s) (Range.project ⟨j,j,j⟩ t)) :
    Valid j (preserve j op ok cap) t := by
  unfold preserve
  split
  · rename_i same
    change Range.word t j ≤ cap
    rw [show Range.word t j = Range.word s j from effects.2.2.1 same]
    exact h
  · exact top_valid

private theorem literal_left (cmp : Cmp) (k v : UInt64) :
    v.toNat ≤ upper cmp true (cmp.eval k v) k.toNat := by
  have bound := Nat.le_of_lt (UInt64.toNat_lt v)
  cases edge : cmp.eval k v <;> cases cmp <;>
    simp_all [Cmp.eval,upper,top,UInt64.lt_iff_toNat_lt,UInt64.le_iff_toNat_le] <;> omega

private theorem literal_right (cmp : Cmp) (k v : UInt64) :
    v.toNat ≤ upper cmp false (cmp.eval v k) k.toNat := by
  have bound := Nat.le_of_lt (UInt64.toNat_lt v)
  cases edge : cmp.eval v k <;> cases cmp <;>
    simp_all [Cmp.eval,upper,top,UInt64.lt_iff_toNat_lt,UInt64.le_iff_toNat_le] <;> omega

private theorem read_upper (read : readArg s a = .ok v) : v.toNat ≤ argUpper a := by
  cases a with
  | reg _ => exact Nat.le_of_lt (UInt64.toNat_lt v)
  | lit k =>
    change Except.ok k = Except.ok v at read
    cases read
    exact Nat.le_refl _

private theorem operation (h : Valid slot cap s) (raw : runOp policy s m op = .ok out) :
    Valid slot (transfer slot op out.ok cap) out.slots := by
  have keep := preserve_sound h (Range.run_permits (⟨slot,slot,slot⟩ : Range.Rule) raw)
  cases op with
  | cmp cmp a b =>
    obtain ⟨same,x,y,left,right,edge⟩ := Range.cmp_values raw
    cases a <;> cases b
    all_goals first | exact keep | skip
    case lit.reg k j =>
      simp only [transfer]
      split
      · rename_i equal
        have sameSlot := beq_iff_eq.mp equal
        subst j
        apply Nat.le_min.mpr ⟨keep,?_⟩
        change Except.ok k = Except.ok x at left
        injection left with hk
        rw [same,Range.seen right,edge,← hk]
        exact literal_left cmp k y
      · exact keep
    case reg.lit j k =>
      simp only [transfer]
      split
      · rename_i equal
        have sameSlot := beq_iff_eq.mp equal
        subst j
        apply Nat.le_min.mpr ⟨keep,?_⟩
        change Except.ok k = Except.ok y at right
        injection right with hk
        rw [same,Range.seen left,edge,← hk]
        exact literal_right cmp k x
      · exact keep
  | bin fn d a b =>
    cases fn <;> first | exact keep | skip
    obtain ⟨x,left,more⟩ := bind_ok raw
    obtain ⟨y,right,done⟩ := bind_ok more
    cases done
    simp only [transfer]
    split
    · rename_i equal
      have same := beq_iff_eq.mp equal
      subst d
      apply Nat.le_min.mpr ⟨keep,?_⟩
      apply Nat.le_trans (Range.set_word_le _ _)
      change (x &&& y).toNat ≤ _
      rw [UInt64.toNat_and]
      exact Nat.le_min.mpr ⟨Nat.le_trans Nat.and_le_left (read_upper left),
        Nat.le_trans Nat.and_le_right (read_upper right)⟩
    · exact keep
  | _ => exact keep

private theorem call_preserves (h : Valid slot cap s) (other : ∀ i, i ∉ args → t[i]? = s[i]?) :
    Valid slot (transfer slot (.call name types args windows) ok cap) t :=
  preserve_sound h (Range.writes other)

private theorem edge_sound (c : Certificate proc) (h : Valid c.slot cap s)
    (step : Range.RawStep proc policy pc s dst t) :
    ∃ out, (dst,out) ∈ edges proc c.slot pc cap ∧ Valid c.slot out t := by
  cases step with
  | jump atPC => exact ⟨cap,by simp [edges,atPC],h⟩
  | @op m instr out yes no atPC raw =>
    refine ⟨_,?_,operation h raw⟩
    cases e : out.ok <;> simp [edges,atPC,e]
  | @windowRefused _ name types args w ws yes atPC =>
    exact ⟨transfer c.slot (.call name types args (w::ws)) false cap,by simp [edges,atPC],
      call_preserves h (fun _ _ => rfl)⟩
  | @call yes no args name types windows atPC ok returned =>
    refine ⟨transfer c.slot (.call name types args windows) ok cap,?_,call_preserves h (Range.call_other _ returned _)⟩
    cases ok <;> simp [edges,atPC]

/-- Every actual visit to an admitted store supplies a representable word,
    including visits after restoring a frame on either exit of a call. -/
theorem Plan.value_fits (plan : Plan proc) (reach : Reachable prog policy root args initial proc pc s)
    (hit : plan.admits pc arg layout = true) (value : readArg s arg = .ok w) : w ≤ layout.maxValue := by
  cases arg with
  | lit => contradiction
  | reg j =>
    obtain ⟨c,_,accepted⟩ := List.any_eq_true.mp hit
    obtain ⟨_,trace⟩ := reach.history
    obtain ⟨cap,found,bound⟩ := Optimize.facts_on_visit c.closed (top_valid (j := c.slot) (s := _))
      (fun eq h => beq_iff_eq.mp eq ▸ Nat.le_trans h (Nat.le_max_right ..))
      (fun h step => edge_sound c h step) (Range.history_visit trace)
    change (c.table[pc]?).join = some cap at found
    obtain ⟨same,fits⟩ := Bool.and_eq_true_iff.mp accepted
    simp only [found,Option.any_some,decide_eq_true_eq] at fits
    have sameSlot := beq_iff_eq.mp same
    subst j
    exact UInt64.le_iff_toNat_le.mpr ((Range.seen value) ▸ Nat.le_trans bound fits)

/-- With the value test discharged, the independent address test still
    refuses a short view without changing any slot or memory region. -/
theorem Plan.reference_store (plan : Plan proc) (reach : Reachable prog policy root args initial proc pc s)
    (hit : plan.admits pc arg layout = true) (view : readByteView s dst = .ok bytes)
    (index : readArg s idx = .ok i) (value : readArg s arg = .ok w) :
    runOp policy s m (.byteStore dst idx arg layout) =
      if bytes.length < i.toNat + layout.bytes then .ok ⟨false,s,m⟩ else
        .ok ⟨true,s,{m with regions := m.regions.set! bytes.region (CopyBytes.writeBytes m.regions[bytes.region]! (bytes.start+i.toNat)
            (fun lane => (w >>> (layout.shiftAt lane).toUInt64).toUInt8) layout.bytes)}⟩ := by
  have fits := UInt64.not_lt.mpr (plan.value_fits reach hit value)
  simp only [runOp,view,index,value,bind,Except.bind,decide_eq_false fits,Bool.or_false,decide_eq_true_eq]
  split
  · rfl
  · cases layout <;> simp [CopyBytes.writeBytes,ByteLayout.bytes,Std.Range.forIn_eq_forIn_range',List.range',Id.run,
      bind,pure,Except.pure,Except.bind]

end Vive.Values.StoredWord
