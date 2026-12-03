-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.ValueABI.Encoding

/-! A complete array of input words has one interpretation when its
recursive domain, tag and padding checks pass. The same array is the
canonical encoding of that value. -/
namespace Vive.Compiler.ValueABI

mutual
  def Shape.value (w : Words) (start : Nat) : Shape → Datum
    | .empty => .empty
    | .scalar d => .integer (decode d (w start))
    | .product head tail => .pair (head.value w start) (tail.value w (start+head.width))
    | .variant choices => .variant (w start).toNat (choices.value w (start+1) (w start).toNat 0)

  def Arms.value (w : Words) (start tag first : Nat) : Arms → Datum
    | .last a => a.value w start
    | .more a tail => if tag = first then a.value w start else tail.value w start tag (first+1)
end

theorem Arms.active {as : Arms} (pick : as.at? tag first = some a) :
    as.value w start tag first = a.value w start := by
  cases as with
  | last _ => simp only [at?] at pick; split at pick <;> cases pick; rfl
  | more _ _ =>
    simp only [at?] at pick
    simp only [value]
    split at pick
    · rw [if_pos ‹tag = first›]; cases pick; rfl
    · rw [if_neg ‹tag ≠ first›]; exact active pick

private theorem variant_window {as : Arms} (pick : as.at? tag 0 = some a) :
    window w i (Shape.variant as).width = w i ::
      (window w (i+1) a.width ++ window w (i+1+a.width) (as.width-a.width)) := by
  have bound := (Arms.payload pick).2.2.1
  rw [← window_add, Nat.add_sub_of_le bound, ← window_head, Shape.width, Nat.add_comm]

/-- Decoding legal input words and re-encoding yields every original
word, including the unused payload of each nested alternative. -/
theorem Shape.encoded (s : Shape) (legal_ : s.legal w i) :
    Encoding s (s.value w i) (window w i s.width) := by
  match s with
  | .empty => exact .empty
  | .scalar d =>
    change InDomain d (decode d (w i)) at legal_
    have e := Encoding.integer legal_
    simpa [Shape.value,Shape.width,window,List.range'_succ,intWord_decode] using e
  | .product h t =>
    rw [Shape.width,window_add]
    exact .pair (h.encoded legal_.1) (t.encoded legal_.2)
  | .variant as =>
    obtain ⟨a,pick,body,pad⟩ := as.selected.mp legal_
    have smaller := (Arms.payload pick).2.2.2
    rw [variant_window pick, (padding_iff _).mp pad, Shape.value, Arms.active pick]
    simpa using Encoding.variant pick (a.encoded body)
termination_by sizeOf s
decreasing_by
  all_goals simp_wf
  all_goals omega

theorem Encoding.interpret (e : Encoding s v xs) (valid : s.valid)
    (raw : window w i s.width = xs) : s.legal w i ∧ s.value w i = v := by
  induction e generalizing i with
  | empty => exact ⟨True.intro, rfl⟩
  | integer bound =>
    have := decode_intWord valid bound
    simp [Shape.width,window,List.range'_succ] at raw
    simp only [Shape.value,Shape.legal,fits,raw,this, and_true]
    exact bound
  | pair left right il ir =>
    rw [Shape.width,window_add] at raw
    obtain ⟨hl,hr⟩ := List.append_inj raw (by simp [left.size])
    obtain ⟨vl,cl⟩ := il valid.1 hl
    obtain ⟨vr,cr⟩ := ir valid.2 hr
    exact ⟨⟨vl,vr⟩,by rw [Shape.value,cl,cr]⟩
  | @variant a v xs as tag pick item ih =>
    rw [variant_window pick, List.cons.injEq] at raw
    have hi := (Arms.payload pick).2.1
    have bound := valid.1
    have ord : (w i).toNat = tag := by
      rw [raw.1, UInt64.toNat_ofNat',Nat.mod_eq_of_lt (by omega)]
    obtain ⟨val,pad⟩ := List.append_inj raw.2 (by simp [item.size])
    obtain ⟨ok,found⟩ := ih (Arms.payloadValid valid.2 pick) val
    refine ⟨?_, by rw [Shape.value,ord,Arms.active pick,found]⟩
    rw [Shape.legal,ord,Arms.selected]
    exact ⟨a,pick,ok,(padding_iff _).mpr pad⟩

theorem Shape.legal_iff (s : Shape) (h : s.valid) :
    s.legal w i ↔ ∃ d, Encoding s d (window w i s.width) :=
  ⟨fun checked => ⟨_,s.encoded checked⟩, fun ⟨_,enc⟩ => (enc.interpret h rfl).1⟩

def words (xs : List UInt64) : Words := fun i => xs[i]!

theorem word_window (xs : List UInt64) : window (words xs) 0 xs.length = xs := by
  apply List.ext_getElem (by simp)
  intro i lhs rhs
  simp [window,words,rhs]

theorem Encoding.injective (h : s.valid) (a : Encoding s v xs) (b : Encoding s u xs) : v = u := by
  have raw : window (words xs) 0 s.width = xs := by rw [← a.size, word_window]
  exact (a.interpret h raw).2.symm.trans (b.interpret h raw).2

instance : Decidable (InDomain d x) := by unfold InDomain; infer_instance

def Shape.encode? : Shape → Datum → Option (List UInt64)
  | .empty, .empty => some []
  | .scalar d, .integer n => if InDomain d n then some [Vive.Core.intWord n] else none
  | .product a b, .pair x y => do return (← a.encode? x) ++ (← b.encode? y)
  | .variant as, .variant i y => do
    let a ← as.at? i 0
    return i.toUInt64 :: ((← a.encode? y) ++ List.replicate (as.width - a.width) 0)
  | _, _ => none

def Shape.decode? (s : Shape) (xs : List UInt64) : Option Datum :=
  if xs.length = s.width ∧ (s.plan 0).run (words xs) then some (s.value (words xs) 0) else none

theorem Encoding.serialize (h : Encoding s d xs) : s.encode? d = some xs := by
  induction h with
  | empty => rfl
  | integer ok => simp [Shape.encode?, ok]
  | pair _ _ l r => simp [Shape.encode?, l,r]
  | variant pick _ ih => simp [Shape.encode?, pick, ih]

theorem Shape.encode_sound {s : Shape} (success : s.encode? v = some xs) : Encoding s v xs := by
  induction v generalizing s xs with
  | empty => cases s <;> cases success; exact .empty
  | integer n =>
    cases s <;> simp only [encode?] at success <;> try contradiction
    split at success <;> cases success
    exact .integer (by assumption)
  | pair v w l r =>
    cases s <;> simp only [encode?] at success <;> try contradiction
    rename_i a b
    cases ha : a.encode? v <;> cases hb : b.encode? w <;> simp [ha,hb] at success
    exact success ▸ Encoding.pair (l ha) (r hb)
  | variant i y ih =>
    cases s <;> simp only [encode?] at success <;> try contradiction
    rename_i as
    cases sel : as.at? i 0 <;> simp [sel] at success
    rename_i a
    cases payload : a.encode? y <;> simp [payload] at success
    exact success ▸ Encoding.variant sel (ih payload)

theorem Shape.decode_iff (s : Shape) (h : s.valid) : s.decode? xs = some v ↔ Encoding s v xs := by
  unfold decode?
  constructor
  · intro ok
    split at ok <;> cases ok
    rename_i good
    have := s.encoded ((s.plan_iff h).mp good.2)
    rwa [← good.1,word_window] at this
  · intro enc
    have raw : window (words xs) 0 s.width = xs := by rw [← enc.size,word_window]
    obtain ⟨valid,eq⟩ := enc.interpret h raw
    rw [if_pos ⟨enc.size,(s.plan_iff h).mpr valid⟩,eq]

/-- The two executable directions are inverses on their accepted domains.
Wrong lengths, noncanonical padding, unknown tags and out-of-range
integers fail to decode. -/
theorem Shape.roundtrip (s : Shape) (h : s.valid) :
    s.encode? d = some ws ↔ s.decode? ws = some d := by
  rw [s.decode_iff h]
  exact ⟨encode_sound, Encoding.serialize⟩

end Vive.Compiler.ValueABI
