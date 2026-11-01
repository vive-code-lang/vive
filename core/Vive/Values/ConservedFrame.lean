import Vive.Values.ConservedBounds
import Vive.Values.RangeReference

namespace Vive.Values.Conserved
open Reference

inductive WordRole where
  | first | middle | stop | cursor (c : Cursor)
  deriving DecidableEq

def Config.slot (p : Config) : WordRole → Nat
  | .first => p.first | .middle => p.middle | .stop => p.stop | .cursor c => p.cursor c

def State.word (s : State) : WordRole → UInt64
  | .first => s.first | .middle => s.middle | .stop => s.stop | .cursor c => s.get c

theorem Config.word_mem (p : Config) (r : WordRole) : p.slot r ∈ p.words := by
  cases r with
  | cursor c => cases c <;> simp [slot,cursor,words]
  | first | middle | stop => simp [slot,words]

private theorem nodup_index {i j v : Nat} {xs : List Nat} (unique : xs.Nodup)
    (left : xs[i]? = some v) (right : xs[j]? = some v) : i = j := by
  induction xs generalizing i j with
  | nil => simp at left
  | cons a rest ih =>
    obtain ⟨fresh,distinct⟩ := List.nodup_cons.mp unique
    cases i with
    | zero =>
      cases j with
      | zero => rfl
      | succ j => cases Option.some.inj left; exact False.elim (fresh (List.mem_of_getElem? right))
    | succ i =>
      cases j with
      | zero => cases Option.some.inj right; exact False.elim (fresh (List.mem_of_getElem? left))
      | succ j => exact congrArg Nat.succ (ih distinct left right)

private def WordRole.index : WordRole → Nat
  | .first => 0 | .middle => 1 | .stop => 2 | .cursor .left => 3 | .cursor .right => 4 | .cursor .out => 5

private theorem Config.word_at (p : Config) (r : WordRole) : p.words[r.index]? = some (p.slot r) := by
  cases r with
  | cursor c => cases c <;> rfl
  | first | middle | stop => rfl

private def WordRole.ofIndex : Nat → WordRole
  | 0 => .first | 1 => .middle | 2 => .stop | 3 => .cursor .left | 4 => .cursor .right | _ => .cursor .out

private theorem WordRole.ofIndex_index (r : WordRole) : ofIndex r.index = r := by
  cases r with
  | cursor c => cases c <;> rfl
  | first | middle | stop => rfl

theorem Config.slot_inj {p : Config} (distinct : p.slots.Nodup) {a b : WordRole}
    (eq : p.slot a = p.slot b) : a = b := by
  have same := nodup_index (List.nodup_cons.mp distinct).2 (p.word_at a) ((p.word_at b).trans (congrArg some eq.symm))
  simpa only [WordRole.ofIndex_index] using congrArg WordRole.ofIndex same

theorem Config.not_storage {p : Config} (distinct : p.slots.Nodup) (r : WordRole) : p.storage ≠ p.slot r := by
  intro same
  exact (List.nodup_cons.mp distinct).1 (same ▸ p.word_mem r)

private def rawWord (s : Slots) (i : Nat) := (readArg s (.reg i)).toOption.getD 0

def project (p : Config) (s : Slots) : State :=
  ⟨rawWord s p.first, rawWord s p.middle, rawWord s p.stop, Range.extent s p.storage,
   rawWord s p.left, rawWord s p.right, rawWord s p.out⟩

/-- A vacant or absent slot has no word observation. This lets the simulation
    describe even a raw frame with missing locals, while an actual read fixes
    the word uniquely. -/
structure Describes (p : Config) (slots : Slots) (s : State) : Prop where
  words : ∀ r w, readArg slots (.reg (p.slot r)) = .ok w → s.word r = w
  length : s.length = Range.extent slots p.storage

private theorem project_word (p : Config) (slots : Slots) (r : WordRole) :
    (project p slots).word r = rawWord slots (p.slot r) := by
  cases r with
  | cursor c => cases c <;> rfl
  | first | middle | stop => rfl

theorem project_describes (p : Config) (slots : Slots) : Describes p slots (project p slots) := by
  refine ⟨?_,rfl⟩
  intro r w read
  simp [project_word,rawWord,read,Except.toOption]

private theorem read_eq (same : t[i]? = s[i]?) : readArg t (.reg i) = readArg s (.reg i) := by
  simp only [readArg,liveAt,same]

theorem Describes.keep (d : Describes p s x) (same : ∀ j ∈ p.slots, t[j]? = s[j]?) : Describes p t x :=
  ⟨fun r w seen => d.words r w (read_eq (same _ (List.mem_cons_of_mem _ (p.word_mem r))) ▸ seen),
   d.length.trans (Range.extent_eq (same _ (List.mem_cons_self ..))).symm⟩

private theorem assigned (s : Slots) (d : Nat) (w : UInt64)
    (seen : readArg (s.set! d (some (.word w))) (.reg d) = .ok v) : v = w := by
  by_cases present : d < s.size
  · simpa [readArg,liveAt,Array.set!_eq_setIfInBounds,Array.getElem?_setIfInBounds_self_of_lt present,
      bind,Except.bind,pure,Except.pure] using seen.symm
  · simp [readArg,liveAt,Array.set!_eq_setIfInBounds,Array.getElem?_setIfInBounds_self,present,
      bind,Except.bind,pure,Except.pure] at seen

private theorem get_put (s : State) (c : Cursor) (v : UInt64) (r : WordRole) :
    (s.put c v).word r = if r = .cursor c then v else s.word r := by
  cases r with
  | cursor k => cases c <;> cases k <;> rfl
  | first | middle | stop => cases c <;> rfl

theorem Describes.put (d : Describes p s x) (distinct : p.slots.Nodup) (c : Cursor) (v : UInt64) :
    Describes p (s.set! (p.cursor c) (some (.word v))) (x.put c v) := by
  refine ⟨?_,?_⟩
  · intro r w seen
    rw [get_put]
    split <;> rename_i eq
    · subst r; exact (assigned _ _ _ seen).symm
    · have ne : p.slot r ≠ p.cursor c := fun h => eq (p.slot_inj distinct (b := .cursor c) h)
      apply d.words r w
      rw [← read_eq (Range.set_other (s := s) (p.cursor c) (some (.word v)) _ (by simpa using ne))]
      exact seen
  · have same := Range.set_other (s := s) (p.cursor c) (some (.word v)) p.storage
      (by simpa using p.not_storage distinct (.cursor c))
    cases c <;> exact d.length.trans (Range.extent_eq same).symm

def Source.produced (s : Slots) (w : UInt64) : Source → Prop
  | .copy i => readArg s (.reg i) = .ok w
  | .increment i => ∃ v, readArg s (.reg i) = .ok v ∧ w = v + 1
  | .other => True

theorem Source.bin_produced (fn : Bin) (a b : Arg) (ra : readArg s a = .ok v) (rb : readArg s b = .ok w) :
    (Source.bin fn a b).produced s (fn.eval v w) := by
  cases fn <;> try trivial
  cases a <;> cases b <;> try trivial
  all_goals simp only [Source.bin]; split <;> rename_i val <;> try trivial
  · rename_i n i
    have eq : n = 1 := beq_iff_eq.mp val
    subst n
    have one : v = 1 := by simpa [readArg,pure,Except.pure] using ra.symm
    exact ⟨w,rb,by simp [IR.Bin.eval,one,UInt64.add_comm]⟩
  · rename_i i n
    have eq : n = 1 := beq_iff_eq.mp val
    subst n
    have one : w = 1 := by simpa [readArg,pure,Except.pure] using rb.symm
    exact ⟨v,ra,by simp [IR.Bin.eval,one]⟩

def Models (e : Event) (p : Config) (s : State) (slots : Slots) :=
  ∃ t, e.permits s t ∧ Describes p slots t

theorem Models.forget : Models .forget p s slots := ⟨_,trivial,project_describes ..⟩
theorem Models.keep (d : Describes p slots s) : Models .keep p s slots := ⟨s,rfl,d⟩

theorem Config.write_models {p : Config} {slots : Slots} (distinct : p.slots.Nodup) (desc : Describes p slots s)
    (d : Nat) (src : Source) (made : src.produced slots w) :
    Models (p.write d src) p s (slots.set! d (some (.word w))) := by
  unfold Config.write
  split <;> rename_i outside
  · apply Models.keep (desc.keep ?_)
    intro j mem
    apply Range.set_other
    simp only [List.mem_singleton]
    intro eq
    exact (by simpa [List.contains_iff_mem] using outside : d ∉ p.slots) (eq ▸ mem)
  generalize found : [Cursor.left,.right,.out].find? (fun c => d == p.cursor c) = selected
  cases selected with
  | none => exact Models.forget
  | some c =>
    have matched : (fun k => d == p.cursor k) c = true := List.find?_some (p := fun k : Cursor => d == p.cursor k) (a := c) found
    have dEq : d = p.cursor c := beq_iff_eq.mp matched
    subst d
    cases src with
    | other => exact Models.forget
    | copy i =>
      change Models (if i == p.startAt c then .start c else .forget) p s _
      split <;> rename_i used
      · have iEq := beq_iff_eq.mp used
        subst i
        have value : (if c == .right then s.middle else s.first) = w := by
          cases c with
          | left | out => exact desc.words .first w made
          | right => exact desc.words .middle w made
        exact ⟨s.put c w,congrArg (s.put c) value.symm,desc.put distinct c w⟩
      · exact Models.forget
    | increment i =>
      change Models (if i == p.cursor c then .inc c else .forget) p s _
      split <;> rename_i used
      · have iEq := beq_iff_eq.mp used
        subst i
        obtain ⟨v,read,rfl⟩ := made
        have value := desc.words (.cursor c) v read
        exact ⟨s.put c (v+1),by simpa [Event.permits,Event.next] using congrArg (fun k => s.put c (k+1)) value.symm,
          desc.put distinct c (v+1)⟩
      · exact Models.forget

theorem Describes.store {p : Config} {ownerId : Nat} (desc : Describes p slots s) (outside : d ∉ p.words)
    (owned : liveAt slots d = .ok (.owner ownerId cells)) (k : Nat) (w : UInt64) :
    Describes p (slots.set! d (some (.owner ownerId (cells.set! k w)))) s := by
  refine ⟨?_,desc.length.trans (Range.store_length owned _).symm⟩
  intro r v seen
  have different : p.slot r ≠ d := fun eq => outside (eq ▸ p.word_mem r)
  have same := Range.set_other (s := slots) d (some (.owner ownerId (cells.set! k w))) _ (by simpa using different)
  exact desc.words r v (read_eq same ▸ seen)

end Vive.Values.Conserved
