-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Optimize.ElementCheck
import Vive.Core.Optimize.SlotRestoreProof
import Vive.Core.Reference.FrameOccupancy.Facts

namespace Vive.Core.ElementCheck
open Reference
open Reference.FrameOccupancy.Composition (resident resident_effect)
open SlotRestore (Holder Located Unchanged Relocation unchangedWord following)

private theorem indexed (read : readIndexed s table = .ok (count,cells)) :
    ∃ root, liveAt s table = .ok root ∧ ∀ i, resident root i = cells[i]?.join := by
  obtain ⟨root,slot,ready⟩ := Result.bind_ok read
  refine ⟨_,slot,?_⟩
  split at ready <;> try contradiction
  all_goals cases ready; intro i; rfl

/-- Every tracked operation reports the presence of its input element.
    In particular this includes refusal on an empty or out-of-range slot. -/
private theorem decision (raw : runOp policy s m op = .ok out) (query : lookup? op = some (table,idx)) :
    ∃ pos root, readArg s idx = .ok pos ∧ liveAt s table = .ok root ∧
      (resident root pos.toNat).isSome = out.ok := by
  unfold lookup? at query
  split at query <;> try contradiction
  · cases query
    obtain ⟨i,root,word,read,done⟩ := resident_effect raw
    refine ⟨i,root,word,read,?_⟩
    cases h : resident root i.toNat <;> simp [h] at done <;> cases done <;> rfl
  · cases query
    obtain ⟨⟨_,cells⟩,source,next⟩ := Result.bind_ok raw
    obtain ⟨root,read,at_⟩ := indexed source
    obtain ⟨i,word,done⟩ := Result.bind_ok next
    cases done
    exact ⟨i,root,word,read,congrArg Option.isSome (at_ _)⟩
  · cases query
    obtain ⟨⟨_,cells⟩,source,next⟩ := Result.bind_ok raw
    obtain ⟨root,read,at_⟩ := indexed source
    obtain ⟨i,word,done⟩ := Result.bind_ok next
    refine ⟨i,root,word,read,?_⟩
    rw [at_]
    dsimp only at done
    split at done <;> cases done
    · rename_i v hit
      rw [hit]
      rfl
    · rename_i missing
      cases h : cells[i.toNat]?.join
      · rfl
      · exact False.elim (missing _ h)

private def Holds (s : Slots) (f : Fact) :=
  ∃ pos root, readArg s f.index = .ok pos ∧ Located f.table s root ∧
    (resident root pos.toNat).isSome = f.answer

private def Known (facts : List Fact) (s : Slots) := ∀ f ∈ facts, Holds s f

private theorem recorded (old : Known facts s) (raw : runOp policy s m op = .ok out) :
    Known (insert used facts op out.ok) s := by
  unfold insert
  split
  · exact old
  · rename_i table idx found
    dsimp only
    split
    · exact old
    intro f mem
    rcases List.mem_cons.mp (List.mem_of_mem_take mem) with rfl | prev
    · obtain ⟨pos,root,word,read,result⟩ := decision raw found
      exact ⟨pos,root,word,fun _ hit => congrArg some (Except.ok.inj (hit.symm.trans read)),result⟩
    · exact old f prev

private theorem moved (old : Known facts s) (keep : Unchanged op ok s t) (move : Relocation op s t) :
    Known (facts.filterMap (carry op ok)) t := by
  intro f mem
  obtain ⟨prev,at_,hit⟩ := List.mem_filterMap.mp mem
  obtain ⟨_,stable,rest⟩ := Option.bind_eq_some.mp hit
  obtain ⟨loc,there,eq⟩ := Option.bind_eq_some.mp rest
  have h : SlotRestore.stableIndex prev.index op ok := by simpa [guard] using stable
  cases eq
  obtain ⟨pos,root,word,read,result⟩ := old prev at_
  exact ⟨pos,root,(unchangedWord h keep).trans word,following there read keep move,result⟩

private theorem retained (old : Known facts s) (raw : runOp policy s m op = .ok out) :
    Known (next used op out.ok facts) out.slots :=
  moved (recorded old raw) (fun _ h => CallFrame.primitive_frame raw h) (fun h x => SlotRestore.relocated raw h x)

private def external : Op → Bool
  | .borrowCell .. | .shas .. | .stake .. | .pack .. | .unpack .. => false
  | _ => true

private theorem foreign (old : Known facts s) (kind : external op) (keep : Unchanged op ok s t) :
    Known (next used op ok facts) t := by
  have no : lookup? op = none := by unfold lookup?; split <;> first | contradiction | rfl
  simp only [next,insert,no]
  exact moved old keep (by
    intro h g x place
    unfold Holder.relocated? at place
    split at place <;> contradiction)

private theorem joined (agreed : intersect a b == a) (seen : Known b s) : Known a s := by
  intro f mem
  rw [← beq_iff_eq.mp agreed] at mem
  exact seen f (List.contains_iff_mem.mp (List.mem_filter.mp mem).2)

private theorem sent {q : CheckedProc} {pc : Nat}
    (here : q.code[pc]? = some (.step op y n)) (possible : ok = true ∨ SlotRestore.refuses op)
    (valid : Known (next used op ok facts) t) :
    ∃ w, ((if ok then y else n),w) ∈ edges q used pc facts ∧ Known w t := by
  refine ⟨_,?_,valid⟩
  cases ok <;> simp_all [edges]
  split <;> simp

private theorem travelled (old : Known facts s) (ran : RawStep q policy i s j t) :
    ∃ w, (j,w) ∈ edges q used i facts ∧ Known w t := by
  cases ran with
  | jump at_ => exact ⟨facts,by simp [edges,at_],old⟩
  | op at_ raw =>
    exact sent at_ ((CallFrame.ordinary raw).imp_right fun r => by simp [SlotRestore.refuses,r]) (retained old raw)
  | denied at_ why =>
    exact sent (ok := false) at_ (.inr (by simp [SlotRestore.refuses,CallFrame.denied why]))
      (foreign old (by cases why <;> rfl) (fun _ _ => rfl))
  | windowRefused at_ =>
    exact sent (ok := false) at_ (.inr rfl) (foreign old rfl (fun _ _ => rfl))
  | scheduled at_ event =>
    exact sent at_ ((CallFrame.scheduled event).imp_right fun r => by simp [SlotRestore.refuses,r])
      (foreign old (by cases event <;> rfl) (fun _ h => CallFrame.scheduled_frame event h))
  | call at_ ok _ =>
    exact sent (ok := ok) at_ (.inr rfl) (foreign old rfl SlotRestore.returns)

private theorem answer (raw : runOp policy s m op = .ok out) (known : Known facts s)
    (hit : ask facts op = some ok) : out.ok = ok := by
  obtain ⟨⟨table,idx⟩,query,more⟩ := Option.bind_eq_some.mp hit
  obtain ⟨f,found,eq⟩ := Option.bind_eq_some.mp more
  obtain ⟨pos,root,word,still,val⟩ := known f (List.mem_of_find?_eq_some found)
  have recognized := List.find?_some found
  change (f.table == Holder.mk table [] && f.index == idx) = true at recognized
  obtain ⟨holder,key⟩ := Bool.and_eq_true_iff.mp recognized
  rw [beq_iff_eq.mp holder] at still
  rw [beq_iff_eq.mp key] at word
  obtain ⟨index,storage,number,read,result⟩ := decision raw query
  cases Except.ok.inj (number.symm.trans word)
  cases Option.some.inj (still storage read)
  exact result.symm.trans (val.trans (Option.some.inj eq))

/-- The selected edge has exactly the interpreter's effect decision on
    every path reaching the instruction, through both outcomes and joins. -/
theorem selected (seen : Analysis.Visit (RawStep p policy) start i s) (site : (sites p)[i]?.join = some ok)
    (here : p.code[i]? = some (.step op y n)) (raw : runOp policy s m op = .ok out) : out.ok = ok := by
  unfold sites at site
  dsimp only at site
  split at site <;> try simp at site
  split at site <;> try simp at site
  rename_i facts solved
  obtain ⟨v,found,valid⟩ := Analysis.facts_on_visit (meaning := Known) solved (by intro _ mem; contradiction)
    joined travelled seen
  simp only [Array.getElem?_mapIdx,here] at site
  change facts[i]?.join.bind (ask · op) = some ok at site
  change facts[i]?.join = some v at found
  rw [found] at site
  exact answer raw valid site

end Vive.Core.ElementCheck
