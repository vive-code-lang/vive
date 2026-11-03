import Vive.Core.SignedProductArithmetic
import Vive.Core.RangeHistory

namespace Vive.Core.SignedProduct
open Reference

private def Valid (f : Facts) (s : Slots) := ∀ i ∈ f, Fits (Range.word s i)

private theorem empty_valid : Valid [] s := by simp [Valid]

private theorem join_right (h : Valid b s) : Valid (join a b) s := fun i member =>
  h i (List.contains_iff_mem.mp (List.mem_filter.mp member).2)

private theorem preserve_sound (h : Valid f s)
    (same : ∀ changed, Range.writtenSlots ok op = some changed → ∀ i, i ∉ changed → t[i]? = s[i]?) :
    Valid (preserve op ok f) t := by
  intro i member
  cases written : Range.writtenSlots ok op with
  | none => simp [preserve,written] at member
  | some changed =>
    obtain ⟨old,away⟩ : i ∈ f ∧ i ∉ changed := by
      simpa [preserve,written,List.contains_iff_mem] using member
    rw [Range.word_eq (same _ written i away)]
    exact h i old

private theorem inserted (h : Valid f s) (value : Fits (Range.word s d)) : Valid (f.insert d) s := by
  intro i mem
  rcases List.mem_insert_iff.mp mem with rfl | old
  · exact value
  · exact h i old

private theorem assigned {s : Slots} {w : UInt64} (fit : Fits w.toNat) :
    Fits (Range.word (s.set! d (some (.word w))) d) := by
  by_cases inside : d < s.size
  · simpa [Range.word,readArg,liveAt,Array.set!_eq_setIfInBounds,Array.getElem?_setIfInBounds_self_of_lt inside,
      bind,Except.bind,pure,Except.pure,Except.toOption] using fit
  · simp [Range.word,readArg,liveAt,Array.set!_eq_setIfInBounds,Array.getElem?_setIfInBounds_self,inside,
      bind,Except.bind,pure,Except.pure,Except.toOption,Fits]

private theorem known_fits (valid : Valid f s) (hit : known f a = true) (read : readArg s a = .ok x) :
    Fits x.toNat := by
  cases a with
  | reg i => simpa [Range.seen read] using valid i (List.contains_iff_mem.mp hit)
  | lit k =>
    change Except.ok k = Except.ok x at read
    cases read
    simpa [known,literalFits,Fits] using hit

private theorem operation (h : Valid f s) (raw : runOp policy s m op = .ok out) :
    Valid (transfer op out.ok f) out.slots := by
  have keep := preserve_sound h (fun _ known => Range.reference_writes raw known)
  cases op with
  | set d a =>
    simp only [transfer]
    split
    · rename_i hit
      obtain ⟨x,read,done⟩ := Result.bind_ok raw
      cases done
      exact inserted keep (assigned (known_fits h hit read))
    · exact keep
  | bin fn d a b =>
    cases fn <;> try exact keep
    case ashr width =>
      cases width <;> try exact keep
      all_goals
        obtain ⟨x,_,more⟩ := Result.bind_ok raw
        obtain ⟨y,_,done⟩ := Result.bind_ok more
        cases done
        apply inserted keep
        apply assigned
        first | exact shift8_fits x y | exact shift16_fits x y
  | _ => exact keep

private theorem call_preserves (h : Valid f s) (other : ∀ i, i ∉ args → t[i]? = s[i]?) :
    Valid (transfer (.call name types args windows) ok f) t :=
  preserve_sound h (fun changed written => by
    change some args = some changed at written
    cases written
    exact other)

private theorem edge_sound (h : Valid f s) (step : Reference.RawStep proc policy pc s dst t) :
    ∃ out, (dst,out) ∈ edges proc pc f ∧ Valid out t := by
  cases step with
  | jump atPC => exact ⟨f,by simp [edges,atPC],h⟩
  | @op m instr out yes no atPC raw =>
    refine ⟨_,?_,operation h raw⟩
    cases e : out.ok <;> simp [edges,atPC,e]
  | @windowRefused _ name types args w ws yes atPC =>
    exact ⟨transfer (.call name types args (w::ws)) false f,by simp [edges,atPC],
      call_preserves h (fun _ _ => rfl)⟩
  | @call yes no args name types windows atPC ok returned =>
    refine ⟨transfer (.call name types args windows) ok f,?_,call_preserves h (Range.call_other _ returned _)⟩
    cases ok <;> simp [edges,atPC]

/-- Every admitted product has a defined int32 multiplication, and extending
    that product gives exactly the word, slots and memory of the checked step. -/
theorem Plan.reference_mul (plan : Plan proc) (reach : Reachable prog policy root args initial proc pc s)
    (hit : plan.admits pc a b = true) (left : readArg s a = .ok x) (right : readArg s b = .ok y) :
    let n := operand x * operand y
    (-2147483648 : Int) ≤ n ∧ n < 2147483648 ∧
      runOp policy s m (.bin .mul dst a b) = .ok ⟨true,s.set! dst (some (.word (encode n))),m⟩ := by
  cases plan with
  | none => contradiction
  | some c =>
    obtain ⟨_,trace⟩ := reach.history
    obtain ⟨f,found,h⟩ := Analysis.facts_on_visit c.closed (empty_valid (s := _))
      (fun eq v => beq_iff_eq.mp eq ▸ join_right v) (fun v step => edge_sound v step) (Range.history_visit trace)
    change (c.table[pc]?).join = some f at found
    simp only [Plan.admits,Option.any_some,found,Bool.and_eq_true] at hit
    obtain ⟨lo,hi,exactWord⟩ := product x y (known_fits h hit.1 left) (known_fits h hit.2 right)
    refine ⟨lo,hi,?_⟩
    simp [runOp,left,right,exactWord,bind,pure,Except.bind,Except.pure]

end Vive.Core.SignedProduct
