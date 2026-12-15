-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Analysis.Flow
import Vive.Core.Optimize.ElementCheck
import Vive.Core.Optimize.SlotRestore.Location
import Vive.Core.ReferenceHistory
import Vive.Core.Reference.FrameOccupancy.Facts

namespace Vive.Core.ElementCheck
open Reference
open Reference.FrameOccupancy.Composition (resident resident_effect)
open SlotRestore (Holder Located Unchanged Relocation)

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

private def measure (root : Value) := readLength #[some root] 0

private theorem measuring (hit : liveAt s table = .ok root) :
    readLength s table = measure root := readLength_congr hit

private def Reflects (root : Value) (pos : UInt64) : Claim → Prop
  | .tested ok => (resident root pos.toNat).isSome = ok
  | .length => ∃ n, measure root = .ok n ∧ pos = n.toUInt64
  | .within => ∃ n, measure root = .ok n ∧ pos.toNat < n

private def Holds (s : Slots) (f : Fact) :=
  ∃ root, Located f.table s root ∧ ∀ pos, readArg s f.index = .ok pos → Reflects root pos f.claim

private def Known (facts : List Fact) (s : Slots) := ∀ f ∈ facts, Holds s f

private theorem remembered (old : Known facts s) (ready : ∀ f, update = some f → Holds s f) :
    Known (remember facts update) s := by
  unfold remember
  split
  · exact old
  · split
    · exact old
    intro f mem
    rcases List.mem_cons.mp (List.mem_of_mem_take mem) with rfl | prev
    · exact ready _ rfl
    · exact old f prev

private theorem recorded (raw : runOp policy s m op = .ok out)
    (hit : observe? used op out.ok = some f) : Holds s f := by
  obtain ⟨⟨table,idx⟩,found,more⟩ := Option.bind_eq_some.mp hit
  obtain ⟨_,_,eq⟩ := Option.bind_eq_some.mp more
  cases eq
  obtain ⟨pos,root,word,read,result⟩ := decision raw found
  refine ⟨root,fun _ hit => congrArg some (Except.ok.inj (hit.symm.trans read)),?_⟩
  intro i key
  cases Except.ok.inj (key.symm.trans word)
  exact result

private theorem measurement (raw : runOp policy s m (.len d table) = .ok out) (separate : d ≠ table) :
    Holds out.slots ⟨⟨table,[]⟩,.reg d,.length⟩ := by
  obtain ⟨n,size,done⟩ := Result.bind_ok raw
  obtain ⟨root,read,_⟩ := Result.bind_ok size
  cases done
  refine ⟨root,?_,fun i pos => ⟨n,(measuring read).symm.trans size,readArg_written pos⟩⟩
  intro x get
  change liveAt (s.set! d (some (.word n.toUInt64))) table = .ok x at get
  rw [liveAt,Range.set_other d _ table (by simpa using Ne.symm separate)] at get
  exact congrArg some (Except.ok.inj (get.symm.trans read))

private theorem comparison (raw : runOp policy s m op = .ok out)
    (tested : less? op = some (idx,limit,edge)) (side : edge = out.ok)
    (pos : readArg out.slots idx = .ok i) : ∃ n, readArg out.slots limit = .ok n ∧ i.toNat < n.toNat := by
  unfold less? at tested
  split at tested <;> try contradiction
  all_goals
    cases tested
    obtain ⟨a,left,more⟩ := Result.bind_ok raw
    obtain ⟨b,right,done⟩ := Result.bind_ok more
    cases done
  · cases Except.ok.inj (left.symm.trans pos)
    exact ⟨b,right,by simpa [IR.Cmp.eval,UInt64.lt_iff_toNat_lt] using side.symm⟩
  · cases Except.ok.inj (right.symm.trans pos)
    exact ⟨a,left,by simpa [IR.Cmp.eval,UInt64.le_iff_toNat_le] using side.symm⟩
  · cases left
    cases pos
    refine ⟨b,right,?_⟩
    have h : 0 ≠ b.toNat := by simpa [IR.Cmp.eval,←UInt64.toNat_inj] using side.symm
    simpa using (show 0 < b.toNat by omega)
  · cases right
    cases pos
    refine ⟨a,left,?_⟩
    have h : a.toNat ≠ 0 := by simpa [IR.Cmp.eval,←UInt64.toNat_inj] using side.symm
    simpa using (show 0 < a.toNat by omega)

private theorem aligned (known : Holds s f) (kind : f.claim = .length)
    (here : readArg s f.index = .ok x) (other : readArg s k = .ok x) :
    Holds s ⟨f.table,k,.length⟩ := by
  obtain ⟨root,placed,value⟩ := known
  refine ⟨root,placed,?_⟩
  intro i at_
  cases Except.ok.inj (at_.symm.trans other)
  rw [kind] at value
  exact value x here

private theorem learned (old : Known facts s)
    (ready : ∀ f ∈ facts, select f = true → Holds s (make f)) :
    Known (learn facts select make) s := by
  refine List.foldlRecOn (motive := fun fs => Known fs s) _ _ old ?_
  intro acc held f mem
  dsimp
  split
  · rename_i yes
    apply remembered held
    intro g hit
    cases hit
    exact ready f mem yes
  · exact held

private theorem derived (old : Known facts out.slots) (raw : runOp policy s m op = .ok out) :
    Known (derive used op out.ok facts) out.slots := by
  unfold derive
  split
  · rename_i a b
    split <;> try assumption
    rename_i ok
    apply learned old
    intro f mem yes
    obtain ⟨x,left,more⟩ := Result.bind_ok raw
    obtain ⟨y,right,done⟩ := Result.bind_ok more
    cases done
    have eq : x = y := by simpa [IR.Cmp.eval] using ok
    subst y
    by_cases h : f.index = .reg a
    · simp [h] at yes ⊢
      exact aligned (old f mem) yes (by rw [h]; exact left) right
    · simp [h] at yes ⊢
      exact aligned (old f mem) yes.1 (by rw [yes.2]; exact right) left
  · rename_i d table
    split <;> try assumption
    rename_i ok
    simp at ok
    apply remembered old
    intro f hit
    cases hit
    exact measurement raw ok.1.1.2
  · split <;> try assumption
    rename_i idx limit edge cmp
    split <;> try assumption
    rename_i side
    apply learned old
    intro f mem yes
    simp at side yes
    obtain ⟨root,placed,value⟩ := old f mem
    rw [yes.1,yes.2] at value
    refine ⟨root,placed,?_⟩
    intro i pos
    obtain ⟨n,word,lt⟩ := comparison raw cmp side.1 pos
    obtain ⟨size,measured,narrow⟩ := value n word
    exact ⟨size,measured,Nat.lt_of_lt_of_le lt (by rw [narrow]; exact Nat.mod_le size _)⟩

private theorem carried (known : SlotRestore.overwrites? op ok = some writes) :
    carry op ok = Option.guard (survives writes ·) := by
  funext f
  obtain ⟨table,idx,claim⟩ := f
  have kept := SlotRestore.keeps_overwrites known
  have after_ := (SlotRestore.holder_overwrites known table).2
  by_cases changed : table.slot ∈ writes <;> cases idx <;>
    simp [carry,Holder.indexedAfter?,SlotRestore.stableIndex,IR.Arg.onRegister,
      Option.guard,survives,kept,after_,changed]
  all_goals split <;> simp_all

theorem carryAll_eq (op : Op) (ok : Bool) (facts : List Fact) :
    carryAll op ok facts = facts.filterMap (carry op ok) := by
  unfold carryAll
  split
  · simp_all
  split
  · have all : survives [] = fun _ => true := by
      funext f
      unfold survives
      cases f.index <;> rfl
    simp [carried (by assumption : SlotRestore.overwrites? op ok = some []),all]
  · rw [carried (by assumption),List.filterMap_eq_filter]
  · rfl

private theorem moved (old : Known facts s) (keep : Unchanged op ok s t) (move : Relocation op s t) :
    Known (carryAll op ok facts) t := by
  rw [carryAll_eq]
  intro f mem
  obtain ⟨prev,at_,hit⟩ := List.mem_filterMap.mp mem
  obtain ⟨_,there,eq⟩ := Option.bind_eq_some.mp hit
  cases eq
  obtain ⟨root,read,result⟩ := old prev at_
  obtain ⟨placed,key⟩ := SlotRestore.indexed_after there read keep move
  exact ⟨root,placed,fun i pos => result i (key.symm.trans pos)⟩

private theorem retained (old : Known facts s) (raw : runOp policy s m op = .ok out) :
    Known (next used op out.ok facts) out.slots := by
  have before : Known (remember facts (observe? used op out.ok)) s := remembered old (fun _ => recorded raw)
  have after := moved before (ok := out.ok) (op := op)
    (fun _ h => CallFrame.primitive_frame raw h) (fun h x => SlotRestore.relocated raw h x)
  exact derived after raw

private def external : Op → Bool
  | .borrowCell .. | .shas .. | .stake .. | .pack .. | .unpack .. | .len .. | .cmp .. => false
  | _ => true

private theorem foreign (old : Known facts s) (kind : external op) (keep : Unchanged op ok s t) :
    Known (next used op ok facts) t := by
  have no : lookup? op = none := by unfold lookup?; split <;> first | contradiction | rfl
  have cmp : less? op = none := by unfold less?; split <;> first | contradiction | rfl
  have empty : ∀ xs, derive used op ok xs = xs := by
    intro xs
    unfold derive
    split <;> try contradiction
    rw [cmp]
  simp only [next,empty,observe?,no,remember,bind,Option.bind]
  exact moved old keep (by
    intro h g x place
    unfold Holder.relocated? at place
    split at place <;> contradiction)

private theorem travelled (old : Known facts s) (ran : RawStep q policy i s j t) :
    ∃ w, (j,w) ∈ edges q used i facts ∧ Known w t := by
  cases ran with
  | jump at_ => exact ⟨facts,by simp [edges,CallFrame.outcomes,at_],old⟩
  | op at_ raw =>
    exact CallFrame.sent at_ (CallFrame.ordinary raw) (retained old raw)
  | denied at_ why =>
    exact CallFrame.sent (ok := false) at_ (.inr (CallFrame.denied why))
      (foreign old (by cases why <;> rfl) (fun _ _ => rfl))
  | windowRefused at_ =>
    exact CallFrame.sent (ok := false) at_ (.inr rfl) (foreign old rfl (fun _ _ => rfl))
  | scheduled at_ event =>
    exact CallFrame.sent at_ (CallFrame.scheduled event)
      (foreign old (by cases event <;> rfl) (fun _ h => CallFrame.scheduled_frame event h))
  | call at_ ok _ =>
    exact CallFrame.sent (ok := ok) at_ (.inr rfl) (foreign old rfl SlotRestore.returns)

private theorem answer (known : Known facts s) (hit : ask dense facts op = some reason)
    (q : lookup? op = some (table,idx)) (pos : readArg s idx = .ok i) (read : liveAt s table = .ok root) :
    Reflects root i reason := by
  obtain ⟨⟨store,key⟩,query,more⟩ := Option.bind_eq_some.mp hit
  cases Option.some.inj (query.symm.trans q)
  obtain ⟨f,found,eq⟩ := Option.bind_eq_some.mp more
  obtain ⟨actual,placed,valid⟩ := known f (List.mem_of_find?_eq_some found)
  have recognized := List.find?_some found
  change (f.table == Holder.mk table [] && f.index == idx && (f.claim.decision (dense table)).isSome) = true at recognized
  obtain ⟨holder,index_⟩ := Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp recognized).1
  rw [beq_iff_eq.mp holder] at placed
  rw [beq_iff_eq.mp index_] at valid
  cases Option.some.inj (placed root read)
  cases eq
  exact valid i pos

private theorem reached (seen : Analysis.Visit (RawStep p policy) start i s)
    (site : (sites p)[i]?.join = some reason) (here : p.code[i]? = some (.step op y n)) :
    ∃ facts, Known facts s ∧ ask (demand p).dense facts op = some reason := by
  unfold sites at site
  dsimp only at site
  split at site <;> try simp at site
  split at site <;> try simp at site
  rename_i facts solved
  obtain ⟨v,found,valid⟩ := Analysis.facts_on_visit (meaning := Known) solved (by intro _ mem; contradiction)
    Analysis.FactRules.joined travelled seen
  simp only [Array.getElem?_mapIdx,here] at site
  change facts[i]?.join.bind (ask (demand p).dense · op) = some reason at site
  change facts[i]?.join = some v at found
  rw [found] at site
  exact ⟨_,valid,site⟩

/-- A decision carried from a previous lookup includes sparse occupancy. -/
theorem selected (seen : Analysis.Visit (RawStep p policy) start i s) (site : (sites p)[i]?.join = some (.tested ok))
    (here : p.code[i]? = some (.step op y n)) (raw : runOp policy s m op = .ok out) : out.ok = ok := by
  obtain ⟨_,known,hit⟩ := reached seen site here
  obtain ⟨⟨table,idx⟩,q,_⟩ := Option.bind_eq_some.mp hit
  obtain ⟨pos,root,word,read,result⟩ := decision raw q
  exact result.symm.trans (answer known hit q word read)

/-- A comparison proves the same extent predicate as the dense native
    guard, even across relocation, arbitrary disjoint calls and backedges. -/
theorem selected_length (seen : Analysis.Visit (RawStep p policy) start i s) (site : (sites p)[i]?.join = some .within)
    (here : p.code[i]? = some (.step (.borrowCell dst table idx) y n))
    (raw : runOp policy s m (.borrowCell dst table idx) = .ok out) :
    ∃ pos size, readArg s idx = .ok pos ∧ readLength s table = .ok size ∧ pos.toNat < size := by
  obtain ⟨_,known,hit⟩ := reached seen site here
  obtain ⟨pos,root,word,read,_⟩ := decision raw rfl
  obtain ⟨size,measured,lt⟩ := answer known hit rfl word read
  exact ⟨pos,size,word,(measuring read).trans measured,lt⟩

/-- A raw slice carries its two endpoints independently of its backing.
    Typed slices have this bound; other storage needs no premise. -/
def SliceFits (s : Slots) (table : Nat) :=
  ∀ cells lo hi, liveAt s table = .ok (.slice cells lo hi) → hi ≤ cells.size

theorem shaped_fits [Resources] (typed : ∀ root, liveAt s table = .ok root →
    FrameOccupancy.Composition.Shaped records (.slice elem) root) : SliceFits s table := by
  intro cells lo hi read
  cases typed _ read with
  | slice _ bounds => exact bounds.2

private theorem slice_cell {cells : Array Value} (top : hi ≤ cells.size) (lt : i < hi-lo) :
    (resident (.slice cells lo hi) i).isSome := by
  have bottom : lo ≤ hi := by omega
  have b : i < (cells.toSubarray lo hi).size := by simpa [Array.toSubarray,Subarray.size,top,bottom] using lt
  simp [resident,b]

theorem borrow_of_in_bounds (raw : runOp policy s m (.borrowCell dst table idx) = .ok out)
    (view : liveAt s table = .ok (.slice cells lo hi)) (read : readArg s idx = .ok k)
    (top : hi ≤ cells.size) (within : k.toNat < hi-lo) : out.ok := by
  obtain ⟨_,_,word,got,status⟩ := decision raw rfl
  cases Except.ok.inj (word.symm.trans read)
  cases Except.ok.inj (got.symm.trans view)
  exact status.symm.trans (slice_cell top within)

private theorem measured_cell (raw : runOp policy s m (.borrowCell dst table idx) = .ok out)
    (read : liveAt s table = .ok root) (measured : readLength s table = .ok n) (lt : i < n)
    (fits : SliceFits s table) : (resident root i).isSome := by
  obtain ⟨_,_,next⟩ := Result.bind_ok raw
  obtain ⟨_,source,done⟩ := Result.bind_ok next
  cases Except.ok.inj (source.symm.trans read)
  unfold readLength at measured
  rw [read] at measured
  dsimp only at done
  split at done <;> try contradiction
  all_goals cases measured
  all_goals first | exact slice_cell (fits _ _ _ read) lt | simp [resident,lt]

/-- An in-range borrow of a well-represented dense value takes the
    success edge. Sparse cells are tested for actual occupancy. -/
theorem selected_borrow (seen : Analysis.Visit (RawStep p policy) start i s) (site : (sites p)[i]?.join = some .within)
    (here : p.code[i]? = some (.step (.borrowCell dst table idx) y n))
    (raw : runOp policy s m (.borrowCell dst table idx) = .ok out) (fits : SliceFits s table) : out.ok := by
  obtain ⟨pos,size,key,len,lt⟩ := selected_length seen site here raw
  obtain ⟨_,root,word,read,result⟩ := decision raw rfl
  cases Except.ok.inj (word.symm.trans key)
  exact result.symm.trans (measured_cell raw read len lt fits)

end Vive.Core.ElementCheck
