-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Optimize.SlotRestore
import Vive.Core.CallFrameProof
import Vive.Core.ReferenceHistory

namespace Vive.Core.SlotRestore
open Reference
variable {s : Slots} {i j k : Nat} {fs : List Nat} {vs : List Value} {h g : Holder}

private def descend : List Nat → Value → Option Value
  | [], v => some v
  | i::path,.record xs => xs[i]?.bind (descend path)
  | _,_ => none

/-- Any read of this logical place must recover the same indexed store. -/
private def Located (h : Holder) (s : Slots) (v : Value) :=
  ∀ x, liveAt s h.slot = .ok x → descend h.fields x = some v

private theorem readInst (h : liveAt (s.set! i (some v)) i = .ok x) : x = v := by
  by_cases inside : i < s.size
  · simpa [liveAt,Array.set!_eq_setIfInBounds,Array.getElem?_setIfInBounds_self_of_lt inside] using h.symm
  · simp [liveAt,Array.set!_eq_setIfInBounds,Array.getElem?_setIfInBounds_self,inside] at h

private theorem gather {fs : List Nat} (reads : fs.mapM (liveAt s) = .ok vs) (hit : fs[j]? = some k) :
    ∃ v, vs[j]? = some v ∧ liveAt s k = .ok v := by
  induction fs generalizing j vs with
  | nil => simp at hit
  | cons i rest ih =>
    rw [List.mapM_cons] at reads
    obtain ⟨v,found,next⟩ := Result.bind_ok reads
    obtain ⟨xs,more,done⟩ := Result.bind_ok next
    cases done
    cases j with
    | zero => cases hit; exact ⟨v,rfl,found⟩
    | succ j => exact ih (vs := xs) (j := j) more hit

private def scatter (s : Slots) (fs : List Nat) (vs : List Value) :=
  (fs.zip vs).foldl (fun frame (i,v) => frame.set! i (some v)) s

private theorem scatter_away (away : k ∉ fs) : (scatter s fs vs)[k]? = s[k]? := by
  induction fs generalizing s vs with
  | nil => rfl
  | cons i fields ih =>
    cases vs with
    | nil => rfl
    | cons v vals =>
      simp only [List.mem_cons,not_or] at away
      change (scatter (s.set! i (some v)) fields vals)[k]? = _
      rw [ih away.2]
      simp [Array.set!_eq_setIfInBounds, Ne.symm away.1]

private theorem scatter_read (field : fs[j]? = some k) (val : vs[j]? = some v)
    (last : k ∉ fs.drop (j+1)) (read : liveAt (scatter s fs vs) k = .ok x) : x = v := by
  induction fs generalizing s vs j with
  | nil => simp at field
  | cons i fields ih =>
    cases vs with
    | nil => simp at val
    | cons u vals =>
      change liveAt (scatter (s.set! i (some u)) fields vals) k = .ok x at read
      cases j with
      | zero =>
        cases field
        cases val
        change k ∉ fields at last
        rw [liveAt,scatter_away last] at read
        exact readInst read
      | succ j => exact ih field val last read

private theorem relocated (raw : runOp policy s m op = .ok out) (there : h.relocated? op = some g)
    (before : Located h s v) : Located g out.slots v := by
  unfold Holder.relocated? at there
  split at there
  · rename_i dst fs
    obtain ⟨j,found,someg⟩ := Option.bind_eq_some.mp there
    cases someg
    have hit : fs[j]? = some h.slot := by
      obtain ⟨bound,test,_⟩ := List.findIdx?_eq_some_iff_getElem.mp found
      simp [bound,beq_iff_eq.mp test]
    obtain ⟨vs,read,done⟩ := Result.bind_ok raw
    cases done
    obtain ⟨inner,assigned,source⟩ := gather read hit
    intro r result
    cases readInst result
    simpa [descend,assigned] using before _ source
  · rename_i src fs
    simp only [guard,bind,pure] at there
    split at there <;> try contradiction
    rename_i eq
    cases beq_iff_eq.mp eq
    split at there <;> try contradiction
    rename_i j rest path
    simp only [Option.some_bind] at there
    obtain ⟨dst,field,there⟩ := Option.bind_eq_some.mp there
    split at there <;> try contradiction
    rename_i last
    cases there
    obtain ⟨payload,read,done⟩ := Result.bind_ok raw
    cases payload <;> try contradiction
    rename_i vs
    cases done
    have sel := before _ read
    rw [path,descend] at sel
    obtain ⟨v0,found,sel⟩ := Option.bind_eq_some.mp sel
    intro r next
    have spare : dst ∉ fs.drop (j+1) := by simpa using last
    cases scatter_read field found spare next
    exact sel
  · contradiction

private def Available (table : Holder) (idx : Arg) (s : Slots) :=
  ∃ pos count cells, readArg s idx = .ok pos ∧ Located table s (.indexed count cells) ∧ cells[pos.toNat]? = some none

private def Holds (f : Option Vacancy) (s : Slots) := ∀ v, f = some v → Available v.table v.index s

private def Unchanged (op : Op) (ok : Bool) (s t : Slots) :=
  ∀ i, CallFrame.keeps {} i ok op → t[i]? = s[i]?

private theorem unchangedWord (still : stableIndex idx op ok) (same : Unchanged op ok s t) :
    readArg t idx = readArg s idx := by
  cases idx with
  | lit n => rfl
  | reg i => simp only [readArg,liveAt,same i still]

private theorem nowVacant (ran : runOp policy s m (.stake table idx elem) = .ok out) (success : out.ok)
    (apart : table ≠ elem) (stable : stableIndex idx (.stake table idx elem) true) :
    Available ⟨table,[]⟩ idx out.slots := by
  have kept : readArg out.slots idx = readArg s idx :=
    unchangedWord stable (by intro i hit; exact CallFrame.primitive_frame ran (by simpa [success] using hit))
  obtain ⟨⟨count,cells⟩,_,read⟩ := Result.bind_ok ran
  obtain ⟨pos,word,read⟩ := Result.bind_ok read
  have known := kept.trans word
  dsimp only at read
  split at read <;> cases read
  · rename_i item found
    have bound : pos.toNat < cells.size := by
      by_cases wide : pos.toNat < cells.size
      · exact wide
      rw [getElem?_neg cells _ wide] at found
      contradiction
    refine ⟨pos,count-1,cells.set! pos.toNat none,known,?_,?_⟩
    · intro x h
      rw [liveAt,Range.set_other elem _ table (by simpa using apart)] at h
      cases readInst h
      rfl
    · simp [Array.set!_eq_setIfInBounds,Array.getElem?_setIfInBounds_self_of_lt bound]
  · contradiction

private theorem puts (ready : Available ⟨table,[]⟩ idx s) (ran : runOp policy s m (.sput table idx elem) = .ok out) :
    out.ok := by
  obtain ⟨pos,n,cells,word,located,vacant⟩ := ready
  obtain ⟨v,read,rest⟩ := Result.bind_ok ran
  obtain ⟨u,hit,value⟩ := Result.bind_ok read
  have same := located _ hit
  cases Option.some.inj same
  cases value
  simp only [word,bind,Except.bind,vacant] at rest
  obtain ⟨_,_,done⟩ := Result.bind_ok rest
  cases done
  rfl

private theorem intact (old : Located h s v) (same : t[h.slot]? = s[h.slot]?) : Located h t v := by
  intro x hit
  apply old
  simpa only [liveAt, same] using hit

private theorem merged {old new_} (ok : join old new_ == old) (valid : Holds new_ s) : Holds old s := by
  unfold join at ok
  split at ok
  · rename_i agree
    simpa [beq_iff_eq.mp agree] using valid
  · cases (beq_iff_eq.mp ok).symm
    intro _ hit
    contradiction

private theorem carried (old : Holds v s)
    (keep : Unchanged op ok s t)
    (reloc : ∀ {h g x}, h.relocated? op = some g → Located h s x → Located g t x) :
    Holds (kept? op ok v) t := by
  intro w hit
  obtain ⟨a,found,rest⟩ := Option.bind_eq_some.mp hit
  obtain ⟨_,guarded,rest⟩ := Option.bind_eq_some.mp rest
  obtain ⟨h,place,eq⟩ := Option.bind_eq_some.mp rest
  have held : stableIndex a.index op ok := by simpa [guard] using guarded
  cases eq
  obtain ⟨pos,count,cells,read,holder,vacancy⟩ := old a found
  refine ⟨pos,count,cells,(unchangedWord held keep).trans read, ?_,vacancy⟩
  unfold Holder.after? at place
  split at place
  · rename_i unchanged
    cases place
    exact intact holder (keep _ unchanged)
  · split at place
    · exact reloc place holder
    · contradiction

private theorem primitive (old : Holds v s) (ran : runOp policy s m op = .ok out) :
    Holds (next op out.ok v) out.slots := by
  have pass : Holds (kept? op out.ok v) out.slots :=
    carried old (fun _ h => CallFrame.primitive_frame ran h) (fun h x => relocated ran h x)
  unfold next
  split
  · rename_i yes
    split
    · rename_i t idx elem
      split
      · rename_i found
        have ⟨apart,stable⟩ := Bool.and_eq_true_iff.mp found
        intro v hit
        cases hit
        exact nowVacant ran yes (by simpa using apart) (by simpa [yes] using stable)
      · intro _ h; contradiction
    · exact pass
  · exact pass

private def Opaque : Op → Bool
  | .stake .. | .pack .. | .unpack .. => false
  | _ => true

private theorem external (old : Holds v s) (kind : Opaque op) (keep : Unchanged op ok s t) :
    Holds (next op ok v) t := by
  have pass : Holds (kept? op ok v) t := carried old keep (by
    intro h g x place
    unfold Holder.relocated? at place
    split at place <;> contradiction)
  unfold next
  split
  · split
    · contradiction
    · exact pass
  · exact pass

private theorem refused (old : Holds v s) : Holds (next op false v) s := by
  intro w hit
  obtain ⟨a,found,rest⟩ := Option.bind_eq_some.mp hit
  obtain ⟨_,_,rest⟩ := Option.bind_eq_some.mp rest
  obtain ⟨h,place,eq⟩ := Option.bind_eq_some.mp rest
  unfold Holder.after? at place
  split at place <;> try contradiction
  cases place
  cases eq
  exact old a found

private theorem returns : Unchanged (.call name types args ws) ok s (restoreArgs (moveArgs s args) args values) := by
  intro i kept
  apply Range.call_other
  intro member
  obtain ⟨pos,at_⟩ := List.mem_iff_getElem?.mp member
  have test := List.all_eq_true.mp kept (i,pos) (List.mem_zipIdx_iff_getElem?.mpr at_)
  simp at test

private theorem routed {q : CheckedProc} {pc : Nat}
    (here : q.code[pc]? = some (.step op y n)) (possible : ok = true ∨ refuses op)
    (valid : Holds (next op ok v) t) :
    ∃ w, ((if ok then y else n),w) ∈ edges q pc v ∧ Holds w t := by
  refine ⟨_,?_,valid⟩
  cases ok <;> simp_all [edges]
  split <;> simp

private theorem step (old : Holds v s) (ran : RawStep q policy i s j t) :
    ∃ w, (j,w) ∈ edges q i v ∧ Holds w t := by
  cases ran with
  | jump at_ => exact ⟨_,by simp [edges,at_],old⟩
  | op at_ raw => exact routed at_ ((CallFrame.ordinary raw).imp_right fun r => by simp [refuses,r]) (primitive old raw)
  | denied at_ why => exact routed (ok := false) at_ (.inr (by simp [refuses,CallFrame.denied why])) (refused old)
  | windowRefused at_ => exact routed (ok := false) at_ (.inr rfl) (refused old)
  | scheduled at_ event =>
    exact routed at_ ((CallFrame.scheduled event).imp_right fun r => by simp [refuses,r])
      (external old (by cases event <;> rfl) (fun _ h => CallFrame.scheduled_frame event h))
  | call at_ ok _ => exact routed (ok := ok) at_ (.inr rfl) (external old rfl returns)

/-- Replacing a tested put by unconditional insertion preserves its
    successful edge on every raw execution that reaches the selected PC. -/
theorem selected (seen : Analysis.Visit (RawStep p policy) start i s)
    (here : p.code[i]? = some (.step (.sput table idx elem) y n))
    (site : (sites p)[i]?.getD false)
    (ran : runOp policy s m (.sput table idx elem) = .ok out) : out.ok := by
  unfold sites at site
  split at site <;> try simp at site
  split at site <;> try simp at site
  rename_i facts solved
  obtain ⟨v,found,valid⟩ := Analysis.facts_on_visit (meaning := Holds) solved (by intro _ hit; contradiction) merged step seen
  change facts[i]?.join = some v at found
  simp only [Array.getElem?_mapIdx,here] at site
  change choose (.step (.sput table idx elem) y n) facts[i]?.join.join = true at site
  rw [found] at site
  exact puts (valid _ (beq_iff_eq.mp site)) ran

end Vive.Core.SlotRestore
