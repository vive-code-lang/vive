import Vive.Core.RangeBounds
import Vive.Core.ReferenceFacts
import Vive.Core.ReferenceHistory

namespace Vive.Core.Range
open Reference

def word (s : Slots) (i : Nat) : Nat := ((readArg s (.reg i)).toOption.getD 0).toNat

/-- Every admitted storage reports its accessible extent in elements. A missing
    descriptor imposes no bound on a machine word. -/
def extent (s : Slots) (i : Nat) := ((OwnerHeaders.header s i).map Prod.snd).getD (2^64)

def project (r : Rule) (s : Slots) : State := ⟨extent s r.storage,word s r.index,word s r.limit⟩

theorem word_eq {s t : Slots} (same : s[i]? = t[i]?) : word s i = word t i := by
  simp [word,readArg,liveAt,same]

theorem extent_eq {s t : Slots} (same : s[i]? = t[i]?) : extent s i = extent t i := by
  simp [extent,OwnerHeaders.header,OwnerHeaders.tag,liveAt,same]

theorem writes {r : Rule} {args : List Nat} (same : ∀ j, j ∉ args → t[j]? = s[j]?) :
    (r.writes args).permits (project r s) (project r t) := by
  refine ⟨fun h => extent_eq (same _ ?_),fun h => word_eq (same _ ?_),fun h => word_eq (same _ ?_),?_,?_⟩
  all_goals simp_all [Rule.writes,List.contains_iff_mem]

theorem set_other {s : Slots} (d : Nat) (v : Option Value) :
    ∀ j, j ∉ [d] → (s.set! d v)[j]? = s[j]? := by
  intro j h
  have ne : d ≠ j := Ne.symm (by simpa using h)
  simp [Array.set!_eq_setIfInBounds,ne]

theorem moved_other (slots : Slots) (args : List Nat) (j : Nat) (outside : j ∉ args) :
    (moveArgs slots args)[j]? = slots[j]? := by
  induction args generalizing slots with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.mem_cons,not_or] at outside
    change (moveArgs (slots.set! a none) rest)[j]? = slots[j]?
    rw [ih _ outside.2]
    simp [Array.set!_eq_setIfInBounds, Ne.symm outside.1]

private theorem assigned_other (slots : Slots) (pairs : List (Nat × α)) (value : α → Option Value)
    (outside : ∀ p ∈ pairs, p.1 ≠ j) :
    (pairs.foldl (fun (s : Slots) (i,k) => s.set! i (value k)) slots)[j]? = slots[j]? := by
  induction pairs generalizing slots with
  | nil => rfl
  | cons p rest ih =>
    simp only [List.foldl_cons]
    rw [ih _ (fun x h => outside x (List.mem_cons_of_mem _ h))]
    obtain ⟨i,k⟩ := p
    have ne := outside (i,k) (by simp)
    simpa [Array.set!_eq_setIfInBounds] using
      (Array.getElem?_setIfInBounds_ne (xs := slots) (a := value k) ne)

/-- Restoring arbitrary returned formals leaves an unpassed caller slot alone. -/
theorem restore_unpassed (saved returned : Slots) (args : List Nat) (j : Nat) (outside : j ∉ args) :
    (restoreArgs saved args returned)[j]? = saved[j]? := by
  rw [restoreArgs, assigned_other]
  intro p h eq
  apply outside
  rw [← eq]
  exact List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp h)

/-- Actual values returned by a callee are arbitrary. Only its passed slots can
    change caller observations after a successful or a refused call. -/
theorem call_other (slots returned : Slots) (args : List Nat) (j : Nat) (outside : j ∉ args) :
    (restoreArgs (moveArgs slots args) args returned)[j]? = slots[j]? := by
  rw [restore_unpassed _ _ _ _ outside, moved_other _ _ _ outside]

/-- With repeated actuals, only the last corresponding formal determines the restored slot. -/
theorem restore_last_actual (saved returned : Slots) (front later : List Nat) (slot : Nat)
    (inside : slot < saved.size) (last : slot ∉ later) :
    (restoreArgs saved (front ++ slot :: later) returned)[slot]? = some returned[front.length]! := by
  let prior := restoreArgs saved front returned
  have fits : slot < prior.size := by simpa only [prior, restoreArgs_size] using inside
  rw [restoreArgs, List.zipIdx_append, List.foldl_append, Nat.zero_add, List.zipIdx_cons, List.foldl_cons]
  change ((later.zipIdx (front.length + 1)).foldl (fun (s : Slots) (i,k) => s.set! i returned[k]!)
    (prior.set! slot returned[front.length]!))[slot]? = _
  rw [assigned_other]
  · simp [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds_self_of_lt fits]
  · intro pair member same
    exact last (same ▸ List.fst_mem_of_mem_zipIdx member)


theorem seen (h : readArg s (.reg i) = .ok v) : word s i = v.toNat := by
  simp [word,h,Except.toOption]

private theorem compare_permits (r : Rule) (fn : Cmp) (a b : Arg)
    (left : readArg s a = .ok l) (right : readArg s b = .ok v) :
    (r.effect (fn.eval l v) (.cmp fn a b)).permits (project r s) (project r s) := by
  refine ⟨fun _ => rfl,fun _ => rfl,fun _ => rfl,?_,by simp [Rule.effect,writtenSlots,Rule.writes]⟩
  intro test
  change r.comparison fn a b (fn.eval l v) = true at test
  cases h : fn.eval l v <;> rw [h] at test <;> cases fn <;> cases a <;> cases b <;>
    simp [Rule.comparison] at test
  all_goals
    obtain ⟨rfl,rfl⟩ := test
    simp [project,seen left,seen right, IR.Cmp.eval,UInt64.lt_iff_toNat_lt,UInt64.le_iff_toNat_le] at h ⊢
    omega

theorem set_word_le {s : Slots} (d : Nat) (w : UInt64) :
    word (s.set! d (some (.word w))) d ≤ w.toNat := by
  by_cases hd : d < s.size
  · simp [word,readArg,liveAt,Array.set!_eq_setIfInBounds,Array.getElem?_setIfInBounds_self_of_lt hd,
      bind,Except.bind,pure,Except.pure,Except.toOption]
  · simp [word,readArg,liveAt,Array.set!_eq_setIfInBounds,Array.getElem?_setIfInBounds_self,hd,
      bind,Except.bind,pure,Except.pure,Except.toOption]

private theorem header_measured (seen : OwnerHeaders.header s i = some h) :
    readLength s i = .ok h.2 := by
  cases found : liveAt s i with
  | error => simp [OwnerHeaders.header,OwnerHeaders.tag,found,Except.toOption] at seen
  | ok value =>
    cases value <;> simp [OwnerHeaders.header,OwnerHeaders.tag,found,Except.toOption] at seen
    all_goals try (cases seen; simp [readLength,found,bind,Except.bind,pure,Except.pure])
    case reference value =>
      cases value <;> simp at seen
      cases seen; simp [readLength,found,bind,Except.bind,pure,Except.pure]

theorem measured_le (raw : readLength s source = .ok n) : n.toUInt64.toNat ≤ extent s source := by
  cases seen : OwnerHeaders.header s source with
  | none =>
    simp only [extent,seen,Option.map_none,Option.getD_none]
    exact Nat.le_of_lt (UInt64.toNat_lt _)
  | some h =>
    have same := header_measured seen
    rw [raw] at same
    have len := Except.ok.inj same
    simp only [extent,seen,Option.map_some,Option.getD_some]
    change n.toUInt64.toNat ≤ h.2
    rw [← len]
    exact Nat.mod_le ..

theorem extent_words (words : readWords s i = .ok xs) : extent s i = xs.size := by
  cases found : liveAt s i with
  | error => simp [readWords,found,bind,Except.bind] at words
  | ok value =>
    cases value <;> simp [extent,OwnerHeaders.header,OwnerHeaders.tag,readWords,found,bind,Except.bind,pure,Except.pure,Except.toOption] at words ⊢
    all_goals try (subst xs; simp [Array.toSubarray,Subarray.size])
    case reference value =>
      cases value <;> simp [bind,Except.bind,pure,Except.pure] at words ⊢
      subst xs; simp [Array.toSubarray,Subarray.size]

private theorem cleared : ({} : Effect).permits s t := by simp [Effect.permits]

private theorem owner_extent {s : Slots} (h : liveAt s i = .ok (.owner ownerId cells)) :
    extent s i = cells.size := by
  simp [extent,OwnerHeaders.header,OwnerHeaders.tag,h,Except.toOption]

theorem store_length (stored : liveAt s d = .ok (.owner ownerId cells)) (j : Nat) :
    extent (s.set! d (some (.owner ownerId (cells.set! k v)))) j = extent s j := by
  by_cases same : j = d
  · subst j
    have hd : d < s.size := by
      by_cases h : d < s.size
      · exact h
      · simp [liveAt,Array.getElem?_eq_none (Nat.le_of_not_gt h)] at stored
    have updated : liveAt (s.set! d (some (.owner ownerId (cells.set! k v)))) d = .ok (.owner ownerId (cells.set! k v)) := by
      simp [liveAt,Array.set!_eq_setIfInBounds,Array.getElem?_setIfInBounds_self_of_lt hd]
    rw [owner_extent updated,owner_extent stored]
    simp [Array.set!_eq_setIfInBounds]
  · exact extent_eq (set_other d _ j (by simpa using same))

private theorem set_pair_other {s : Slots} (a b : Nat) (v w : Option Value) :
    ∀ j, j ∉ [a,b] → ((s.set! a v).set! b w)[j]? = s[j]? := by
  intro j outside
  simp only [List.mem_cons,List.mem_nil_iff,or_false,not_or] at outside
  rw [set_other b w j (by simpa using outside.2),set_other a v j (by simpa using outside.1)]

private theorem ensured_slot {i : Nat} {s : Slots} {step : Result Reference.Effect} (ran : step = .ok out)
    (stable : Result.Ensures (fun out : Reference.Effect => out.slots[i]? = s[i]?) step) :
    out.slots[i]? = s[i]? := by
  unfold Result.Ensures at stable
  exact stable out ran

private theorem success_writes {i : Nat} {writes : List Nat} {s : Slots} {step : Result Reference.Effect} (ran : step = .ok out)
    (outside : i ∉ (if out.ok then writes else []))
    (stable : Result.Ensures (fun y : Reference.Effect =>
      i ∉ (if y.ok then writes else []) → y.slots[i]? = s[i]?) step) :
    out.slots[i]? = s[i]? := by
  unfold Result.Ensures at stable
  exact stable out ran outside

/-- The listed writes cover the real reference update, including occupancy.
    On a modeled refusal, the list may be smaller than on success. -/
theorem reference_writes {s : Slots} (raw : runOp policy s m op = .ok out)
    (known : writtenSlots out.ok op = some changed) :
    ∀ i, i ∉ changed → out.slots[i]? = s[i]? := by
  cases op <;> try contradiction
  case destination op =>
    cases known
    intro i outside
    apply ensured_slot raw
    cases op <;> simp only [destinationWrites,List.mem_cons,List.mem_nil_iff,or_false,not_or] at outside
    all_goals simp only [runOp, Reference.destinationOp]
    all_goals repeat' first
      | intro _
      | simp (disch := omega) only [Result.ensures_bind, Result.ensures_pure, Result.ensures_throw,
          Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds_ne]
      | split
  case object op =>
    cases known
    intro i outside
    exact Reference.object_frame raw (by simpa using outside)
  case host h =>
    cases known
    rcases (Reference.host_frame raw).2 with same | ⟨d,v,dest,changed⟩
    · rw [same]; exact fun _ _ => rfl
    · rw [dest,changed]; exact set_other d (some v)
  case alloc d size =>
    cases known
    obtain ⟨_,_,h⟩ := Reference.alloc_frame raw
    rcases h with ⟨_,same⟩ | ⟨_,_,same⟩
    · rw [same]; exact fun _ _ => rfl
    · rw [same]; exact set_other d _
  case fromWords d items =>
    cases known
    rcases Reference.from_words_frame raw with same | ⟨_,same⟩
    · rw [same]; exact fun _ _ => rfl
    · rw [same]; exact set_other d _
  case put | take | sput | stake | smove | cellStorage | exchangeField =>
    cases known
    intro i outside
    apply success_writes raw outside
    simp only [runOp]
    repeat' first
      | intro _
      | simp (disch := omega) only [Result.ensures_bind, Result.ensures_pure, Result.ensures_throw,
          if_true, if_false, List.mem_cons,List.mem_nil_iff,or_false,not_or,Array.set!_eq_setIfInBounds,
          Array.getElem?_setIfInBounds_ne]
      | split
  case exchange | reserve | shrinkTo | swap | compactOpen | shas | openSpan | octetFind | capacity | scap | slen | compactLast =>
    cases known
    intro i outside
    simp only [List.mem_cons,List.mem_nil_iff,or_false,not_or] at outside
    apply ensured_slot raw
    simp only [runOp]
    repeat' first
      | intro _
      | simp (disch := omega) only [Result.ensures_bind, Result.ensures_pure, Result.ensures_throw,
          Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds_ne]
      | split
  case clear d =>
    cases raw; cases known; exact set_other d _
  case byteLoad dst src idx layout =>
    obtain ⟨_,_,next⟩ := Result.bind_ok raw
    obtain ⟨_,_,done⟩ := Result.bind_ok next
    dsimp only at done
    split at done <;> cases done <;> cases known
    · exact fun _ _ => rfl
    · exact set_other dst _
  case octetLoad dst src idx layout =>
    obtain ⟨view,_,next⟩ := Result.bind_ok raw
    cases view <;> try contradiction
    case slice cells start stop =>
      obtain ⟨_,_,done⟩ := Result.bind_ok next
      dsimp only at done
      split at done
      · cases done; cases known; exact fun _ _ => rfl
      · obtain ⟨_,_,lanes⟩ := Result.bind_ok done
        obtain ⟨_,_,finish⟩ := Result.bind_ok lanes
        cases finish; cases known; exact set_other dst _
  case byteStore dst idx arg layout =>
    obtain ⟨_,_,next⟩ := Result.bind_ok raw
    obtain ⟨_,_,next⟩ := Result.bind_ok next
    obtain ⟨_,_,done⟩ := Result.bind_ok next
    dsimp only at done
    split at done
    · cases done; exact fun _ _ => rfl
    · obtain ⟨_,_,last⟩ := Result.bind_ok done
      obtain ⟨_,_,finish⟩ := Result.bind_ok last
      cases finish; exact fun _ _ => rfl
  case set d a =>
    obtain ⟨v,_,done⟩ := Result.bind_ok raw
    cases done; cases known; exact set_other d _
  case scalar d form =>
    obtain ⟨result,_,done⟩ := Result.bind_ok raw
    cases result <;> cases done <;> cases known
    · exact fun _ _ => rfl
    · exact set_other d _
  case countZeros side d a =>
    obtain ⟨v,_,done⟩ := Result.bind_ok raw
    cases done; cases known; exact set_other d _
  case equalViews d a b =>
    obtain ⟨_,_,done⟩ := Result.bind_ok raw
    cases done; cases known; exact set_other d _
  case bin fn d a b =>
    obtain ⟨v,_,next⟩ := Result.bind_ok raw
    obtain ⟨w,_,done⟩ := Result.bind_ok next
    cases done; cases known; exact set_other d _
  case divmod q rem a b =>
    obtain ⟨v,_,next⟩ := Result.bind_ok raw
    obtain ⟨w,_,done⟩ := Result.bind_ok next
    split at done <;> cases done <;> cases known
    · exact fun _ _ => rfl
    · exact set_pair_other q rem _ _
  case cmp fn a b =>
    obtain ⟨v,_,next⟩ := Result.bind_ok raw
    obtain ⟨w,_,done⟩ := Result.bind_ok next
    cases done; exact fun _ _ => rfl
  case lookup d table =>
    obtain ⟨v,_,done⟩ := Result.bind_ok raw
    cases found : table.words[v.toNat]? <;> simp [found,pure,Except.pure] at done <;> subst out <;> cases known
    · exact fun _ _ => rfl
    · exact set_other d _
  case select fn d a b yes no =>
    obtain ⟨v,_,next⟩ := Result.bind_ok raw
    obtain ⟨w,_,next⟩ := Result.bind_ok next
    obtain ⟨k,_,done⟩ := Result.bind_ok next
    cases done; cases known; exact set_other d _
  case move src dst =>
    obtain ⟨v,_,done⟩ := Result.bind_ok raw
    cases done; cases known; exact set_pair_other src dst _ _
  case endLoans fields =>
    cases raw; cases known
    exact moved_other s _
  case lendOctets d _ =>
    obtain ⟨⟨_,_⟩,_,done⟩ := Result.bind_ok raw
    cases done; cases known; exact set_other d _
  case returnOctets _ d _ =>
    obtain ⟨⟨_,_⟩,_,done⟩ := Result.bind_ok raw
    cases done; cases known; exact set_other d _
  case openWindow window =>
    obtain ⟨d,src,off,count,series⟩ := window
    obtain ⟨_,_,raw⟩ := Result.bind_ok raw
    obtain ⟨_,_,raw⟩ := Result.bind_ok raw
    obtain ⟨_,_,raw⟩ := Result.bind_ok raw
    split at raw <;> cases raw <;> cases known
    · exact set_other d _
    · exact fun _ _ => rfl
  case caseOf src tag fields borrowed =>
    obtain ⟨⟨active,payload⟩,_,raw⟩ := Result.bind_ok raw
    dsimp only at raw
    split at raw <;> cases raw <;> cases known
    · exact fun _ _ => rfl
    · intro i outside
      cases borrowed <;> simp only [Bool.false_eq_true,if_false,if_true,List.mem_cons,not_or] at outside ⊢
      · rw [assigned_other, set_other src none i (by simpa using outside.1)]
        exact fun pair member equal => outside.2 (equal ▸ (List.of_mem_zip member).1)
      · apply assigned_other s (fields.zip payload) (fun v => some (.reference v))
        exact fun pair member equal => outside (equal ▸ (List.of_mem_zip member).1)
  case pack dst fields | inject dst _ fields =>
    obtain ⟨values,_,done⟩ := Result.bind_ok raw
    cases done; cases known
    intro i outside
    simp only [List.mem_cons,not_or] at outside
    rw [set_other dst _ i (by simpa using outside.1)]
    exact moved_other s _ i outside.2
  case unpack src fields =>
    obtain ⟨value,_,done⟩ := Result.bind_ok raw
    cases value <;> try contradiction
    case record vs =>
      cases done; cases known
      intro i outside
      simp only [List.mem_cons,not_or] at outside
      rw [assigned_other, set_other src none i (by simpa using outside.1)]
      intro pair member equal
      obtain ⟨field,v⟩ := pair
      exact outside.2 (equal ▸ (List.of_mem_zip member).1)
  case drop d =>
    obtain ⟨v,_,done⟩ := Result.bind_ok raw
    cases done; cases known; exact set_other d _
  case borrowCell d store index =>
    obtain ⟨_,_,next⟩ := Result.bind_ok raw
    obtain ⟨_,_,next⟩ := Result.bind_ok next
    dsimp only at next
    split at next <;> try contradiction
    all_goals
      obtain ⟨value,_,done⟩ := Result.bind_ok next
      cases value <;> cases done <;> cases known
      · exact fun _ _ => rfl
      · exact set_other d _
  case load d src a =>
    obtain ⟨cells,_,next⟩ := Result.bind_ok raw
    obtain ⟨v,_,done⟩ := Result.bind_ok next
    cases found : cells[v.toNat]? <;> simp [found,pure,Except.pure] at done <;> subst out <;> cases known
    · exact fun _ _ => rfl
    · exact set_other d _
  case store d idx arg =>
    obtain ⟨v,_,next⟩ := Result.bind_ok raw
    cases v <;> try contradiction
    obtain ⟨i,_,next⟩ := Result.bind_ok next
    obtain ⟨w,_,done⟩ := Result.bind_ok next
    split at done <;> cases done <;> cases known
    · exact fun _ _ => rfl
    · exact set_other d _
  case copyWithin d first stop dest =>
    obtain ⟨⟨_, live⟩, _, next⟩ := Result.bind_ok raw
    obtain ⟨a, _, next⟩ := Result.bind_ok next
    obtain ⟨b, _, next⟩ := Result.bind_ok next
    obtain ⟨c, _, done⟩ := Result.bind_ok next
    cases found : IndexedBuffer.copyWithin live a.toNat b.toNat c.toNat <;>
      simp [found, pure, Except.pure] at done <;> subst out <;> cases known
    · exact fun _ _ => rfl
    · exact set_other d _
  case copyFromSlice d first stop src =>
    obtain ⟨⟨_, live⟩, _, next⟩ := Result.bind_ok raw
    obtain ⟨a, _, next⟩ := Result.bind_ok next
    obtain ⟨b, _, next⟩ := Result.bind_ok next
    obtain ⟨source, _, done⟩ := Result.bind_ok next
    cases found : IndexedBuffer.copyFromSlice live a.toNat b.toNat source <;>
      simp [found, pure, Except.pure] at done <;> subst out <;> cases known
    · exact fun _ _ => rfl
    · exact set_other d _
  case appendSlice d src =>
    obtain ⟨⟨cap, live⟩, _, next⟩ := Result.bind_ok raw
    obtain ⟨source, _, done⟩ := Result.bind_ok next
    cases found : IndexedBuffer.appendSlice live cap source <;>
      simp [found, pure, Except.pure] at done <;> subst out <;> cases known
    · exact fun _ _ => rfl
    · exact set_other d _
  case smoveWithin d first stop dest =>
    obtain ⟨⟨_, cells⟩, _, next⟩ := Result.bind_ok raw
    obtain ⟨a, _, next⟩ := Result.bind_ok next
    obtain ⟨b, _, next⟩ := Result.bind_ok next
    obtain ⟨c, _, done⟩ := Result.bind_ok next
    cases found : IndexedBuffer.moveWithin cells a.toNat b.toNat c.toNat <;>
      simp [found, pure, Except.pure] at done <;> subst out <;> cases known
    · exact fun _ _ => rfl
    · exact set_other d _
  case srotate d first cut stop =>
    obtain ⟨⟨_, cells⟩, _, next⟩ := Result.bind_ok raw
    obtain ⟨a, _, next⟩ := Result.bind_ok next
    obtain ⟨b, _, next⟩ := Result.bind_ok next
    obtain ⟨c, _, done⟩ := Result.bind_ok next
    cases found : IndexedBuffer.rotateOccupied cells a.toNat b.toNat c.toNat <;>
      simp [found, pure, Except.pure] at done <;> subst out <;> cases known
    · exact fun _ _ => rfl
    · exact set_other d _
  case extendWithin d first stop =>
    obtain ⟨⟨cap, live⟩, _, next⟩ := Result.bind_ok raw
    obtain ⟨a, _, next⟩ := Result.bind_ok next
    obtain ⟨b, _, done⟩ := Result.bind_ok next
    cases found : IndexedBuffer.extendWithin live cap a.toNat b.toNat <;>
      simp [found, pure, Except.pure] at done <;> subst out <;> cases known
    · exact fun _ _ => rfl
    · exact set_other d _
  case reverseRange d first count =>
    obtain ⟨⟨cap, live⟩, _, next⟩ := Result.bind_ok raw
    obtain ⟨a, _, next⟩ := Result.bind_ok next
    obtain ⟨b, _, done⟩ := Result.bind_ok next
    cases found : IndexedBuffer.reverseRange live a.toNat b.toNat <;>
      simp [found, pure, Except.pure] at done <;> subst out <;> cases known
    · exact fun _ _ => rfl
    · exact set_other d _
  case smask d arr start =>
    obtain ⟨⟨_,_⟩,_,first⟩ := Result.bind_ok raw
    obtain ⟨_,_,done⟩ := Result.bind_ok first
    cases done; cases known; exact set_other d _
  case sfind d arr start limit =>
    obtain ⟨⟨_,_⟩,_,first⟩ := Result.bind_ok raw
    obtain ⟨_,_,second⟩ := Result.bind_ok first
    obtain ⟨_,_,done⟩ := Result.bind_ok second
    cases done; cases known; exact set_other d _
  case len d src =>
    obtain ⟨n,_,done⟩ := Result.bind_ok raw
    cases done; cases known; exact set_other d _

theorem run_permits (r : Rule) (raw : runOp policy s m op = .ok out) :
    (r.effect out.ok op).permits (project r s) (project r out.slots) := by
  have ordinary : (((writtenSlots out.ok op).map r.writes).getD ({} : Effect)).permits
      (project r s) (project r out.slots) := by
    cases known : writtenSlots out.ok op with
    | none => exact cleared
    | some changed => exact writes (reference_writes raw known)
  cases op <;> try exact ordinary
  case cmp fn a b =>
    obtain ⟨v,left,next⟩ := Result.bind_ok raw
    obtain ⟨w,right,done⟩ := Result.bind_ok next
    cases done
    exact compare_permits r fn a b left right
  case store dst idx value =>
    obtain ⟨v,stored,next⟩ := Result.bind_ok raw
    cases v <;> try contradiction
    obtain ⟨i,_,next⟩ := Result.bind_ok next
    obtain ⟨w,_,done⟩ := Result.bind_ok next
    split at done <;> cases done
    · exact ordinary
    · obtain ⟨_,idx,lim,test,len⟩ := writes (r := r) (set_other (s := s) dst _)
      exact ⟨fun _ => store_length stored _,idx,lim,test,len⟩
  case len d src =>
    obtain ⟨n,read,done⟩ := Result.bind_ok raw
    cases done
    obtain ⟨len,idx,lim,other,_⟩ := writes (r := r) (set_other (s := s) d (some (.word n.toUInt64)))
    refine ⟨len,idx,lim,other,?_⟩
    intro used
    simp only [Rule.effect,writtenSlots,Bool.and_eq_true,beq_iff_eq,bne_iff_ne] at used
    obtain ⟨⟨hd,hs⟩,ne⟩ := used
    change word _ r.limit ≤ extent _ r.storage
    rw [← hd,← hs,extent_eq (set_other (s := s) d _ src (by simpa using Ne.symm ne))]
    exact Nat.le_trans (set_word_le d _) (measured_le read)

private theorem step_edge {r : Rule} (atPC : proc.code[pc]? = some (.step op yes no))
    (permits : (r.effect ok op).permits s t) :
    Step (r.graph proc) pc s (if ok then yes else no) t := by
  refine ⟨_,?_,permits⟩
  cases ok <;> simp [Rule.graph,atPC,Rule.edges]

private theorem project_visit (r : Rule) (v : Analysis.Visit (RawStep proc policy) start pc s) :
    Analysis.Visit (Step (r.graph proc)) (project r start) pc (project r s) := by
  induction v with
  | entry => exact .entry
  | next _ edge prior =>
    apply Analysis.Visit.next prior
    cases edge with
    | jump atPC =>
      refine ⟨r.writes [],?_,writes (fun _ _ => rfl)⟩
      simp [Rule.graph,atPC,Rule.edges]
    | op atPC executed => exact step_edge atPC (run_permits r executed)
    | scheduled atPC obs =>
      apply step_edge atPC
      cases obs <;> exact cleared
    | denied atPC why =>
      apply step_edge (ok := false) atPC
      cases why <;> first | exact writes (fun _ _ => rfl) | exact cleared
    | windowRefused atPC => exact step_edge (ok := false) atPC (writes (fun _ _ => rfl))
    | call atPC ok returned =>
      apply step_edge atPC
      exact writes (call_other _ returned _)

private theorem cert_read {c : Certificate proc gated}
    (entry : gated = true → word start c.rule.limit ≤ extent start c.rule.storage)
    (trace : Analysis.Visit (RawStep proc policy) start pc s) (hit : c.admits pc owner idx = true)
    (index : readArg s idx = .ok v) : v.toNat < extent s owner := by
  have safe := c.in_bounds entry (project_visit c.rule trace) hit
  obtain ⟨o,tag⟩ := Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hit).1
  have same := beq_iff_eq.mp o
  cases idx with
  | lit => contradiction
  | reg i =>
    have sameIndex : i = c.rule.index := beq_iff_eq.mp tag
    subst i
    change word s c.rule.index < extent s c.rule.storage at safe
    simpa only [seen index,same] using safe

def Plan.guardsHold (p : Plan proc) (s : Slots) := ∀ g ∈ p.guards, word s g.2 ≤ extent s g.1

theorem Plan.reference_bound {p : Plan proc} (gate : hot = true → p.guardsHold start)
    (trace : Analysis.Visit (RawStep proc policy) start pc s) (hit : p.admits hot pc owner idx = true)
    (index : readArg s idx = .ok v) : v.toNat < extent s owner := by
  rcases Bool.or_eq_true_iff.mp hit with known | version
  · obtain ⟨c,_,allowed⟩ := List.any_eq_true.mp known
    exact cert_read (by simp) trace allowed index
  · obtain ⟨isHot,guarded⟩ := Bool.and_eq_true_iff.mp version
    obtain ⟨c,member,allowed⟩ := List.any_eq_true.mp guarded
    apply cert_read _ trace allowed index
    intro _
    apply gate isHot (c.rule.storage,c.rule.limit)
    exact p.contains_guard member

theorem Plan.reference_load {p : Plan proc} (gate : hot = true → p.guardsHold start)
    (trace : Analysis.Visit (RawStep proc policy) start pc s) (hit : p.admits hot pc owner idx = true)
    (view : readWords s owner = .ok xs) (index : readArg s idx = .ok v) (d : Nat) :
    ∃ w, xs[v.toNat]? = some w ∧ runOp policy s m (.load d owner idx) =
      .ok ⟨true,s.set! d (some (.word w)),m⟩ := by
  have bound := p.reference_bound gate trace hit index
  rw [extent_words view] at bound
  have cell := getElem?_pos xs v.toNat bound
  exact ⟨_,cell,by simp [runOp,view,index,cell,bind,Except.bind,pure,Except.pure]⟩

theorem Plan.reference_store {p : Plan proc} {ownerId : Nat} (gate : hot = true → p.guardsHold start)
    (trace : Analysis.Visit (RawStep proc policy) start pc s) (hit : p.admits hot pc owner idx = true)
    (view : liveAt s owner = .ok (.owner ownerId cells)) (index : readArg s idx = .ok v)
    (value : readArg s a = .ok w) :
    runOp policy s m (.store owner idx a) = .ok ⟨true,s.set! owner (some (.owner ownerId (cells.set! v.toNat w))),m⟩ := by
  have bound := p.reference_bound gate trace hit index
  rw [owner_extent view] at bound
  simp [runOp,view,index,value,bound,bind,Except.bind,pure,Except.pure]

private theorem Plan.byte_fits {p : Plan proc} (gate : hot = true → p.guardsHold start)
    (trace : Analysis.Visit (RawStep proc policy) start pc s) (hit : p.admits hot pc owner idx = true)
    (view : liveAt s owner = .ok (.byteView bytes)) (index : readArg s idx = .ok v) :
    ¬ v.toNat + ByteLayout.u8.bytes > bytes.length := by
  have inside := p.reference_bound gate trace hit index
  simp [extent,OwnerHeaders.header,OwnerHeaders.tag,view,Except.toOption] at inside
  simp only [ByteLayout.bytes]
  omega

theorem Plan.reference_byte_load {p : Plan proc} (gate : hot = true → p.guardsHold start)
    (trace : Analysis.Visit (RawStep proc policy) start pc s) (hit : p.admits hot pc owner idx = true)
    (view : liveAt s owner = .ok (.byteView bytes)) (index : readArg s idx = .ok v) (dst : Nat) :
    runOp policy s m (.byteLoad dst owner idx .u8) =
      .ok ⟨true,s.set! dst (some (.word (bytes.wordAt m v.toNat .u8))),m⟩ := by
  have read : readByteView s owner = .ok bytes := by simp [readByteView,view,bind,Except.bind,pure,Except.pure]
  simp [runOp,read,index,p.byte_fits gate trace hit view index,bind,Except.bind,pure,Except.pure]

/-- Only the index test disappears. An oversized value refuses before any byte
    is written, including when a previous loop iteration already wrote to memory. -/
theorem Plan.reference_byte_store {p : Plan proc} (gate : hot = true → p.guardsHold start)
    (trace : Analysis.Visit (RawStep proc policy) start pc s) (hit : p.admits hot pc owner idx = true)
    (view : liveAt s owner = .ok (.byteView bytes)) (index : readArg s idx = .ok v)
    (value : readArg s a = .ok w) :
    runOp policy s m (.byteStore owner idx a .u8) =
      if !bytes.external || w > ByteLayout.u8.maxValue then .ok ⟨false,s,m⟩ else
        let data := m.regions[bytes.region]!.set! (bytes.start + v.toNat) w.toUInt8
        .ok ⟨true,s,{m with regions := bytes.region.set m.regions data}⟩ := by
  have read : readByteView s owner = .ok bytes := by simp [readByteView,view,bind,Except.bind,pure,Except.pure]
  by_cases ok : bytes.external
  case neg => simp [runOp,read,index,value,ok,bind,Except.bind,pure,Except.pure]
  by_cases wide : w > ByteLayout.u8.maxValue
  · simp [runOp,read,index,value,wide,ok,p.byte_fits gate trace hit view index,bind,Except.bind,pure,Except.pure]
  · simp [runOp,read,index,value,wide,ok,p.byte_fits gate trace hit view index,bind,Except.bind,pure,Except.pure]
    rfl

end Vive.Core.Range
