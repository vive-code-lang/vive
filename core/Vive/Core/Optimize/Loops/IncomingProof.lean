-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Optimize.Loops.Incoming
import Vive.Core.Optimize.ReturnBoundsProof

namespace Vive.Core.Loops.Incoming
open Reference

def length (s : Slots) (i : Nat) := (readLength s i).toOption.getD 0

theorem length_congr (eq : s[i]?.join = t[j]?.join) : length s i = length t j := by
  simp only [length,readLength,liveAt,eq]
  cases t[j]?.join <;> rfl

theorem bytes_length (read : readByteView s i = .ok v) : length s i = v.length := by
  obtain ⟨x,live,done⟩ := Result.bind_ok read
  cases x <;> try contradiction
  cases done
  simp [length,readLength,live,Except.toOption,pure,bind,Except.pure,Except.bind]

private def Valid (kept : List Nat) (row : Extents) (s : Slots) :=
  ∀ i n, (i,n) ∈ row → i ∈ kept ∧ n ≤ length s i

private theorem lookup_mem {row : Extents} (found : row.lookup i = some n) : (i,n) ∈ row := by
  obtain ⟨_,_,rfl,_⟩ := List.lookup_eq_some_iff.mp found
  simp

private theorem meet_valid (h : Valid kept b s) : Valid kept (meet a b) s := by
  intro i n member
  obtain ⟨⟨j,k⟩,_,found⟩ := List.mem_filterMap.mp member
  obtain ⟨m,hit,eq⟩ := Option.map_eq_some'.mp found
  cases eq
  obtain ⟨held,large⟩ := h i m (lookup_mem hit)
  exact ⟨held,Nat.le_trans (Nat.min_le_right k m) large⟩

private theorem extend_valid (h : Valid kept row s) (held : i ∈ kept) (large : n ≤ length s i) :
    Valid kept (extend row i n) s := by
  unfold extend
  split
  · exact h
  · intro j v member
    rcases List.mem_cons.mp member with same|old
    · cases same; exact ⟨held,large⟩
    · exact h j v (List.mem_filter.mp old).1

private theorem field_size (raw : runOp policy s m op = .ok out)
    (ok : out.ok = true) (found : field kept op = some (i,n)) : i ∈ kept ∧ n ≤ length s i := by
  unfold field at found
  split at found <;> try contradiction
  all_goals
    split at found <;> try contradiction
    rename_i held
    cases found
    refine ⟨List.contains_iff_mem.mp held,?_⟩
    obtain ⟨view,read,next⟩ := Result.bind_ok raw
    obtain ⟨offset,index,more⟩ := Result.bind_ok next
    cases index
    rw [bytes_length read]
  · dsimp only at more
    split at more
    · cases more; cases ok
    · omega
  · obtain ⟨_,_,done⟩ := Result.bind_ok more
    dsimp only at done
    split at done
    · cases done; cases ok
    · rename_i fit
      simp at fit
      omega

private theorem valid_frame (h : Valid kept row s) (same : ∀ i ∈ kept, s[i]? = t[i]?) :
    Valid kept row t := by
  intro i n member
  obtain ⟨held,large⟩ := h i n member
  exact ⟨held,length_congr (congrArg Option.join (same i held)) ▸ large⟩

private def Propagates (p : CheckedProc) (kept : List Nat) (pc : Nat) (s : Slots) (dst : Nat) (t : Slots) :=
  ∀ row, Valid kept row s → ∃ out, (dst,out) ∈ next p kept pc row ∧ Valid kept out t

private theorem next_valid (raw : RawStep p policy pc s dst t)
    (same : ∀ i ∈ kept, s[i]? = t[i]?) : Propagates p kept pc s dst t := by
  intro row valid
  cases raw with
  | jump site | windowRefused site | denied site _ => exact ⟨row,by simp [next,site],valid⟩
  | scheduled site event =>
    refine ⟨row,?_,valid_frame valid same⟩
    cases event <;> simp [next,site,field] <;> cases ‹Bool› <;> simp
  | @op m op out yes no site raw =>
    cases ok : out.ok with
    | false => exact ⟨row,by simp [next,site],valid_frame valid same⟩
    | true =>
      cases new : field kept op with
      | none => exact ⟨row,by simp [next,site,new],valid_frame valid same⟩
      | some pair =>
        obtain ⟨i,n⟩ := pair
        obtain ⟨held,size⟩ := field_size raw ok new
        exact ⟨extend row i n,by simp [next,site,new],valid_frame (extend_valid valid held size) same⟩
  | call site ok _ => exact ⟨row,by cases ok <;> simp [next,site,field],valid_frame valid same⟩

private theorem replay (input : ReturnBounds.InputEvidence prog inputs)
    (path : History prog policy proc start pc s)
    (found : prog.procs.find? (·.decl.name == proc.decl.name) = some proc) :
    Analysis.Visit (Propagates proc (inputs.getD proc.decl.name [])) start pc s := by
  induction path with
  | entry => exact .entry
  | jump _ site prev => exact .next (prev found) (next_valid (policy := policy) (.jump site) (fun _ _ => rfl))
  | windowRefused _ site _ prev => exact .next (prev found) (next_valid (policy := policy) (.windowRefused site) (fun _ _ => rfl))
  | op path site raw prev => exact .next (prev found) (next_valid (.op site raw)
      (fun _ h => (input.holds h found path).trans (input.holds h found (.op path site raw)).symm))
  | call path site prepared target body done prev _ =>
    have exitPath := History.call path site prepared target body done
    exact .next (prev found) (next_valid (policy := policy) (.call site _ _)
      (fun _ h => (input.holds h found path).trans (input.holds h found exitPath).symm))

private theorem replay_provider (input : InputPlan.Held prog inputs grant)
    (path : Provider.History prog policy grant proc start pc s) (here : proc ∈ prog.procs) :
    Analysis.Visit (Propagates proc (inputs.getD proc.decl.name [])) start pc s := by
  induction path with
  | entry => exact .entry
  | jump _ site prev => exact .next (prev here) (next_valid (policy := policy) (.jump site) (fun _ _ => rfl))
  | windowRefused _ site _ prev => exact .next (prev here) (next_valid (policy := policy) (.windowRefused site) (fun _ _ => rfl))
  | denied _ site why prev => exact .next (prev here) (next_valid (policy := policy) (.denied site (Provider.mayDeny why)) (fun _ _ => rfl))
  | scheduled path site raw prev =>
    exact .next (prev here) (next_valid (policy := policy) (.scheduled site raw)
      (fun i h => (input.source here path i h).trans (input.source here (.scheduled path site raw) i h).symm))
  | op path site raw prev => exact .next (prev here) (next_valid (.op site raw)
      (fun i h => (input.source here path i h).trans (input.source here (.op path site raw) i h).symm))
  | call path site prepared target body done prev _ =>
    have exitPath := Provider.History.call path site prepared target body done
    exact .next (prev here) (next_valid (policy := policy) (.call site _ _)
      (fun i h => (input.source here path i h).trans (input.source here exitPath i h).symm))
  | native path site prepared target leaf reply prev =>
    have exitPath := Provider.History.native path site prepared target leaf reply
    exact .next (prev here) (next_valid (policy := policy) (.call site _ _)
      (fun i h => (input.source here path i h).trans (input.source here exitPath i h).symm))

private theorem observed_valid (walk : Analysis.Visit (Propagates proc kept) start pc s) :
    Valid kept ((observed proc kept)[pc]?.join.getD []) s := by
  have empty : ∀ s, Valid kept [] s := fun _ _ _ h => by cases h
  unfold observed
  split
  · cases solved : Analysis.forward proc.code.size [] meet (next proc kept) with
    | none => simp [solved,empty]
    | some table =>
      obtain ⟨row,hit,good⟩ := Analysis.facts_on_visit (meaning := Valid kept) solved (empty _)
        (fun eq ok => beq_iff_eq.mp eq ▸ meet_valid ok)
        (fun valid edge => edge _ valid) walk
      change table[pc]?.join = some row at hit
      simpa only [solved,hit,Option.getD_some] using good
  · exact empty _

private theorem window_bound (path : Analysis.Visit (RawStep proc policy) start pc s)
    (hit : large (p := proc) bounds pc size count) (read : readArg s count = .ok n) :
    size ≤ n.toNat := by
  cases count with
  | lit k => cases read; exact of_decide_eq_true hit
  | reg i =>
    have got := bounds.get.gap_on_visit path hit
    simpa [GapPlan.values,Range.seen read] using got

private theorem materialized (path : Analysis.Visit (RawStep proc policy) start pc s)
    (available : Valid kept (minima.get[pc]?.join.getD []) s)
    (current : Valid kept row s)
    (support : (basis (p := proc) minima bounds pc args ws j n).holds row n)
    (prepared : prepareCall s args ws = .ok (some (values,parents))) :
    n ≤ length (entrySlots callee values) j := by
  cases pos : args[j]? with
  | none => simp [basis,pos,Basis.holds] at support
  | some i =>
    have inside : j < values.size := by
      rw [prepare_size prepared]
      exact (List.getElem?_eq_some_iff.mp pos).1
    have entered : (entrySlots callee values)[j]? = values[j]? := by
      rw [entrySlots,Array.getElem?_append_left inside]
    rcases prepared_extent prepared pos with ⟨plain,eq⟩ | ⟨window,member,child,count,loc,read,slot,size⟩
    · have absent : ws.any (·.position == j) = false := by
        apply Bool.eq_false_iff.mpr
        intro hit
        obtain ⟨w,h,same⟩ := List.any_eq_true.mp hit
        exact plain w h (beq_iff_eq.mp same)
      have same : (entrySlots callee values)[j]?.join = s[i]?.join := by rw [entered,eq,CallInventory.value_eq_join]; rfl
      rw [length_congr same]
      have bound (r : Extents) (valid : Valid kept r s) (room : (r.lookup i).any (n ≤ ·)) : n ≤ length s i := by
        cases found : r.lookup i with
        | none => simp [found] at room
        | some m =>
          have enough : n ≤ m := by simpa [found] using room
          exact Nat.le_trans enough (valid i m (lookup_mem found)).2
      simp only [basis,pos,absent,Bool.false_eq_true,if_false] at support
      split at support
      · exact bound _ available (by assumption)
      · exact bound _ current support
    · have present : ws.any (·.position == j) = true := List.any_eq_true.mpr ⟨window,member,by simp [loc]⟩
      simp only [basis,pos,present,if_true] at support
      split at support
      · rename_i sized
        have enough := List.all_eq_true.mp sized window member
        have checked := window_bound path (bounds := bounds) (size := n) (by simpa [loc] using enough) read
        simpa [length,readLength,liveAt,entered,slot,size,bind,pure,Except.bind,Except.pure,Except.toOption] using checked
      · contradiction

private theorem enter_call (check : closed prog root inputs rows)
    (member : p ∈ prog.procs) (walk : Analysis.Visit (Propagates p (inputs.getD p.decl.name [])) start pc s)
    (path : Analysis.Visit (RawStep p policy) start pc s)
    (previous : Valid (inputs.getD p.decl.name []) (rows.getD p.decl.name []) s)
    (site : p.code[pc]? = some (.step (.call name types args ws) yes no))
    (prepared : prepareCall s args ws = .ok (some (values,parents)))
    (found : prog.procs.find? (·.decl.name == name) = some q) :
    prog.procs.find? (·.decl.name == q.decl.name) = some q ∧
    Valid (inputs.getD q.decl.name []) (rows.getD q.decl.name []) (entrySlots q values) := by
  have all := (Bool.and_eq_true_iff.mp check).2
  have nameEq : q.decl.name = name := beq_iff_eq.mp (List.find?_some (p := fun w : CheckedProc => w.decl.name == name) found)
  subst name
  have parent := List.all_eq_true.mp all p (member)
  have child := List.all_eq_true.mp all q (List.mem_of_find?_eq_some found)
  refine ⟨found,?_⟩
  intro j n listed
  have held := List.all_eq_true.mp (Bool.and_eq_true_iff.mp child).1 (j,n) listed
  have checked := List.all_eq_true.mp (Bool.and_eq_true_iff.mp parent).2 pc
    (List.mem_range.mpr (Array.getElem?_eq_some_iff.mp site).1)
  simp only [site] at checked
  have supported := List.all_eq_true.mp checked (j,n) listed
  exact ⟨List.contains_iff_mem.mp held,materialized (minima := Thunk.mk fun _ => Incoming.observed p (inputs.getD p.decl.name []))
    path (observed_valid walk) previous supported prepared⟩

private theorem saved_valid (inputsOK : ReturnBounds.InputEvidence prog inputs)
    (rootLookup : prog.procs.find? (·.decl.name == root.decl.name) = some root)
    (check : closed prog root.decl.name inputs rows)
    (saved : SavedPath prog policy root initial proc start stack) :
    prog.procs.find? (·.decl.name == proc.decl.name) = some proc ∧
    Valid (inputs.getD proc.decl.name []) (rows.getD proc.decl.name []) start := by
  obtain ⟨empty,_⟩ := Bool.and_eq_true_iff.mp check
  induction saved with
  | root =>
    have none := List.all_eq_true.mp empty root.decl.name List.mem_cons_self
    exact ⟨rootLookup,by simp [Valid,List.isEmpty_iff.mp none]⟩
  | @push p start stack pc s name types args ws yes no values parents q outer path site prepared found ih =>
    have previous := valid_frame ih.2 (fun _ kept => (inputsOK.holds kept ih.1 path).symm)
    exact enter_call check (List.mem_of_find?_eq_some ih.1) (replay inputsOK path ih.1)
      path.toRaw previous site prepared found

/-- Reusing the entry values as a call's abstract outputs leaves every
    slot unchanged, even when several formals capture the same slot. -/
private theorem repeatInputs (s : Slots) (xs : List Nat) :
    restoreArgs (moveArgs s xs) xs ((xs.map (fun i => s[i]!)).toArray) = s := by
  apply Array.ext (by simp [restoreArgs_size,moveArgs_size])
  intro i h valid
  have eq := ScalarInputs.restoreArgs_preserves_slot (i := i) s ((xs.map (fun i => s[i]!)).toArray) xs
    (fun _ pair => ByteInputs.restores_input (prepare_empty s xs) pair rfl)
  simpa only [Array.getElem?_eq_getElem h,Array.getElem?_eq_getElem valid,Option.some.injEq] using eq

/-- The first arm's abstract call admits unchanged observations. This
    proves the prefix used at the second arm with its real capture frame
    even if that arm runs before its sibling has taken a single step. -/
private theorem atLaunch (startPC : Provider.LaunchPC p pc atPC)
    (path : Analysis.Visit (RawStep p policy) start pc s)
    (proof : Analysis.Visit (Propagates p kept) start pc s) :
    Analysis.Visit (RawStep p policy) start atPC s ∧
      Analysis.Visit (Propagates p kept) start atPC s := by
  cases startPC with
  | current => exact ⟨path,proof⟩
  | @sibling _ _ _ xs _ left =>
    have step : RawStep p policy pc s atPC s := by
      have call := RawStep.call (s := s) (policy := policy) left true ((xs.map (fun i => s[i]!)).toArray)
      simpa [repeatInputs] using call
    exact ⟨.next path step,.next proof (next_valid step (fun _ _ => rfl))⟩

private theorem arrived (inputsOK : InputPlan.Held prog inputs grant)
    (rootLookup : prog.procs.find? (·.decl.name == root.decl.name) = some root)
    (check : closed prog root.decl.name inputs rows)
    (saved : Provider.Arrival prog policy grant root initial proc start) :
    prog.procs.find? (·.decl.name == proc.decl.name) = some proc ∧
    Valid (inputs.getD proc.decl.name []) (rows.getD proc.decl.name []) start := by
  obtain ⟨empty,_⟩ := Bool.and_eq_true_iff.mp check
  induction saved with
  | root =>
    have none := List.all_eq_true.mp empty root.decl.name List.mem_cons_self
    exact ⟨rootLookup,by simp [Valid,List.isEmpty_iff.mp none]⟩
  | called outer path launch site prepared found ih =>
    have member := List.mem_of_find?_eq_some ih.1
    have previous := valid_frame ih.2 (fun i keep => (inputsOK.source member path i keep).symm)
    obtain ⟨raw,walk⟩ := atLaunch launch path.toRaw (replay_provider inputsOK path member)
    exact enter_call check member walk raw previous site prepared found

/-- A minimum used by a specialized helper is true on every interpreter
    prefix from this root, including recursive calls, aliases and refusals. -/
theorem valid_at (inputsOK : ReturnBounds.InputEvidence prog inputs)
    (rootLookup : prog.procs.find? (·.decl.name == root.decl.name) = some root)
    (reached : Reachable prog policy root args initial proc pc s)
    (used : ((validateExtents prog root.decl.name inputs proposed).getD proc.decl.name []).lookup j = some n) :
    n ≤ length s j := by
  rcases validated_extents prog root.decl.name inputs proposed with empty | all
  · simp [empty] at used
  obtain ⟨start,stack,saved,path⟩ := reached.calls
  obtain ⟨found,valid⟩ := saved_valid inputsOK rootLookup all saved
  have current := valid_frame valid (fun _ kept => (inputsOK.holds kept found path).symm)
  exact (current j n (lookup_mem used)).2

theorem valid_provider (inputsOK : InputPlan.Held prog inputs grant)
    (rootLookup : prog.procs.find? (·.decl.name == root.decl.name) = some root)
    (saved : Provider.Arrival prog policy grant root initial proc start)
    (path : Provider.History prog policy grant proc start pc s)
    (used : ((validateExtents prog root.decl.name inputs proposed).getD proc.decl.name []).lookup j = some n) :
    n ≤ length s j := by
  rcases validated_extents prog root.decl.name inputs proposed with empty | all
  · simp [empty] at used
  obtain ⟨found,valid⟩ := arrived inputsOK rootLookup all saved
  have current := valid_frame valid (fun i keep => (inputsOK.source (List.mem_of_find?_eq_some found) path i keep).symm)
  exact (current j n (lookup_mem used)).2

end Vive.Core.Loops.Incoming
