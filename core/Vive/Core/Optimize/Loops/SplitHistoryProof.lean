-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Optimize.Loops.EffectProof

/-! A split cannot reach its own instruction with a stale label. On the
    first visit, each label names an instruction that has already been
    reached. On later visits, intersection only removes labels. -/
namespace Vive.Core.Loops.SplitHistory

private abbrev Row := Array (Option Backing)
private abbrev Rows := Array (Option Row)

private def Names (row : Row) (pc : Nat) : Prop :=
  ∃ (j : Nat) (v : Backing) (side : Bool), row[j]? = some (some v) ∧ v.splits.contains pc side

variable {row old out : Row} {pc i dst : Nat} {rows : Rows}

private theorem fetch (a : Array (Option α)) (j : Nat) : a[j]! = (a[j]?).join := by
  rw [getElem!_def]
  cases a[j]? <;> rfl

private theorem Names.merge (h : Names (old.zipWith Backing.common out) pc) : Names old pc := by
  obtain ⟨j,v,side,eq,bit⟩ := h
  rw [Array.getElem?_zipWith] at eq
  split at eq <;> try contradiction
  rename_i a b left right
  simp only [Option.some.injEq, Backing.common, Option.bind_eq_bind,Option.bind_eq_some,Option.pure_def] at eq
  obtain ⟨x,rfl,y,rfl,_,_,rfl⟩ := eq
  refine ⟨j,x,side,left,?_⟩
  change (x.splits.intersect y.splits).contains pc side at bit
  rw [contains_intersect] at bit
  exact (Bool.and_eq_true_iff.mp bit).1

/-- At the instruction about to issue a fresh label, no live descriptor
    can still hold a label from a previous visit to this instruction. -/
private def Issued (rows : Rows) : Prop :=
  ∀ dst row, (rows[dst]?).join = some row →
    ∀ site, Names row site → (rows[site]?).join.isSome ∧ site ≠ dst

private theorem Issued.empty : Issued (Array.replicate n none) := by
  intro dst row eq
  simp [Array.getElem?_replicate] at eq
  split at eq <;> contradiction

private theorem reached_set (h : (rows[i]?).join.isSome) :
    ((rows.set! dst (some row))[i]?).join.isSome := by
  rw [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds]
  split
  · subst dst
    split
    · rfl
    · rename_i bound; rw [getElem?_neg rows i bound] at h; contradiction
  · exact h

/-- On the first visit a new mark comes from a reached row. On later
    visits only marks already known at this destination can survive. -/
private theorem Issued.join (h : Issued rows)
    (ready : ∀ i, Names out i → (rows[i]?).join.isSome) :
    Issued (rows.set! dst (some ((rows[dst]!).elim out (fun old => old.zipWith Backing.common out)))) := by
  intro j row eq i marked
  rw [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds] at eq
  suffices (rows[i]?).join.isSome ∧ i ≠ j from ⟨reached_set this.1,this.2⟩
  split at eq
  · subst j
    split at eq
    next lt =>
      rw [getElem!_pos rows dst lt] at eq
      cases live : rows[dst] with
      | some prev =>
        simp [live] at eq
        subst row
        exact h dst prev (by simp [lt,live]) i (Names.merge marked)
      | none =>
        simp [live] at eq
        subst row
        have seen := ready i marked
        exact ⟨seen,fun same => by subst i; simp [lt,live] at seen⟩
    next => contradiction
  · exact h j row eq i marked

/-- Produced descriptors may only inherit reached labels. New labels
    also satisfy this invariant because their source row already exists. -/
private def Supported (rs : Rows) (b : Backing) :=
  ∀ i s, b.splits.contains i s → (rs[i]?).join.isSome
private def Ready (rs : Rows) (r : Row) :=
  ∀ i, Names r i → (rs[i]?).join.isSome

variable {rows : Rows} {n i pc : Nat} {b : Backing} {r : Row}

private theorem unmarked (h : b.splits = {}) : Supported rows b := by
  intro i s hit
  cases s <;> simp [h,contains] at hit

private theorem Supported.seed (h : Backing.entry p slots i = some b) : Supported rows b := by
  apply unmarked
  dsimp only [Backing.entry] at h
  split at h
  · cases h; rfl
  · simp only [Option.bind_eq_bind,Option.pure_def,Option.some_bind,Option.bind_eq_some] at h
    obtain ⟨_,_,h⟩ := h
    split at h <;> (try split at h) <;> cases h <;> rfl

private theorem initial (sel : Array Nat) : Ready rows (sel.map (Backing.entry p slots)) := by
  rintro i ⟨j,v,side,at_,used⟩
  simp only [Array.getElem?_map,Option.map_eq_some'] at at_
  obtain ⟨k,_,got⟩ := at_
  exact Supported.seed got i side used

private theorem Supported.generated (get : Nat → Option Backing)
    (exists_ : ∀ i b, get i = some b → Supported rows b)
    (made : Backing.generated? p slots pc get op = some (i,b)) : Supported rows b := by
  unfold Backing.generated? at made
  split at made <;> (try split at made)
  all_goals try {cases made <;> exact unmarked rfl}
  all_goals
    simp only [Option.bind_eq_bind,Option.pure_def,Option.some_bind,Option.bind_eq_some,Option.some.injEq,Prod.mk.injEq] at made
    obtain ⟨v,seen,_,rfl⟩ := made
    exact exists_ _ v seen

private theorem Ready.put (h : Ready rows r) (dst : Option Nat)
    (ok : ∀ b, v = some b → Supported rows b) :
    Ready rows (dst.elim r fun j => r.set! j v) := by
  cases dst
  · exact h
  rename_i n
  change Ready rows (r.set! n v)
  rintro i ⟨j,b,s,at_,used⟩
  rw [Array.set!_eq_setIfInBounds,Array.getElem?_setIfInBounds] at at_
  split at at_
  · split at at_
    · exact ok b (Option.some.inj at_) i s used
    · contradiction
  · exact h i ⟨j,b,s,at_,used⟩

private theorem Ready.filter (h : Ready rows r) (changed : Nat → Bool) :
    Ready rows (r.mapIdx fun j v => if changed j then none else v) := by
  rintro i ⟨j,b,s,at_,used⟩
  simp only [Array.getElem?_mapIdx,Option.map_eq_some'] at at_
  obtain ⟨v,got,known⟩ := at_
  split at known
  · contradiction
  · exact h i ⟨j,b,s,by rw [got,known],used⟩

private theorem Ready.empty : Ready rows (Array.replicate n none) := by
  rintro i ⟨j,b,s,at_,_⟩
  simp [Array.getElem?_replicate] at at_

private theorem Ready.get (h : Ready rows r) (got : r[i]! = some b) : Supported rows b := by
  intro pc side valid
  exact h pc ⟨i,b,side,by simpa [fetch,Option.join,Option.bind_eq_some] using got,valid⟩

private theorem Ready.transfer (h : Ready rows r)
    (known : ∀ (i : Nat) b, r[i]! = some b → (rows[pc]?).join.isSome)
    (indices : Array (Option Nat)) (sel : Array Nat) :
    Ready rows (Backing.transfer cursor p slots indices sel sites pc r exit) := by
  let get := fun (i : Nat) => indices[i]!.bind fun j => r[j]!
  have seen i b (hit : get i = some b) : Supported rows b ∧ (rows[pc]?).join.isSome := by
    obtain ⟨j,_,got⟩ := Option.bind_eq_some.mp hit
    exact ⟨h.get got,known j b got⟩
  have inherited (i : Nat) (side : Bool) : ∀ b, ((get i).map fun v =>
      {root := v.root, offset := none, splits := v.splits.inherit pc side : Backing}) = some b → Supported rows b := by
    intro b hit
    obtain ⟨parent,found,rfl⟩ := Option.map_eq_some'.mp hit
    intro k s mark
    simp only [contains_inherit,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at mark
    rcases mark with old | ⟨rfl,_⟩
    · exact (seen i parent found).1 _ _ old
    · exact (seen i parent found).2
  unfold Backing.transfer
  split
  · rename_i op yes no step
    dsimp only
    generalize cursor.onOp op exit = changed
    generalize k : (if changed.external then Array.replicate sel.size none else if changed.descriptors != 0 then
            r.mapIdx fun j v => if changed.descriptors.testBit sel[j]! then none else v
          else r) = kept
    have ok : Ready rows kept := by
      rw [←k]
      split
      · exact Ready.empty
      · split
        · exact h.filter _
        · exact h
    split
    · exact ok
    · split
      all_goals try
        rename_i home v got
        have issued : Supported rows v := Supported.generated get (fun i b e => (seen i b e).1) got
        refine Ready.put ?_ _ (fun b e => by cases Option.some.inj e; exact issued)
      all_goals
        split
        · exact ok
        · split
          · exact ok
          · exact (ok.put _ (inherited _ false)).put _ (inherited _ true)
  · exact h

private theorem Issued.next (h : Issued rows) :
    Ready rows (Backing.transfer cursor p slots indices sel sites pc rows[pc]!.get! exit) := by
  rw [fetch]
  cases old : (rows[pc]?).join with
  | none =>
    rw [Option.get!_none]
    apply Ready.transfer
    · exact Ready.empty (n := 0)
    · intro i b hit
      change (#[] : Row)[i]! = some b at hit
      rw [fetch] at hit
      simp at hit
  | some row =>
    rw [Option.get!_some]
    apply Ready.transfer
    · exact fun i mark => (h pc row old i mark).1
    · intro i b hit; rw [old]; rfl

private theorem Issued.edges {step : SSA.Exit → Row} (h : Issued rows) (ready : ∀ e, Ready rows (step e))
    (xs : List (Nat × SSA.Exit)) (work : List Nat) :
    Issued (xs.foldl (Backing.arrive step) (work,rows)).2 := by
  let inv := fun st : List Nat × Rows => Issued st.2 ∧ ∀ e, Ready st.2 (step e)
  suffices inv (xs.foldl (Backing.arrive step) (work,rows)) from this.1
  refine List.foldlRecOn (motive := inv) _ _ ⟨h,ready⟩ ?_
  rintro ⟨todo,rs⟩ ⟨valid,live⟩ ⟨dst,exit⟩ _
  dsimp only [Backing.arrive]
  repeat' first | exact ⟨valid,live⟩ | split
  exact ⟨valid.join (live exit),fun e i marked => reached_set (live e i marked)⟩

private theorem Issued.solve (valid : Issued rows) :
    Issued ((Backing.solve (Backing.transfer cursor p slots indices sel sites) p [0] rows).getD #[]) := by
  cases h : Backing.solve (Backing.transfer cursor p slots indices sel sites) p [0] rows with
  | none => exact Issued.empty (n := 0)
  | some rs =>
    refine Backing.solve.partial_correctness _ _ (fun _ before after => Issued before → Issued after)
      ?_ _ _ _ h valid
    intro solve ih todo before after ran ok
    cases todo with
    | nil => cases ran; exact ok
    | cons pc rest => exact ih _ _ _ ran (ok.edges (fun e => ok.next) _ _)

private theorem Issued.fresh (h : Issued rows) (table : SlotTable p) (indices : Array (Option Nat))
    (seen : (⟨indices,rows,table⟩ : Backings p).at? pc i = some b) : b.splits.Fresh pc := by
  simp only [Backings.at?,Option.bind_eq_bind,Option.bind_eq_some] at seen
  obtain ⟨r,got,j,_,v⟩ := seen
  intro side
  cases mark : b.splits.contains pc side
  · rfl
  · exact False.elim ((h pc r got pc ⟨j,b,side,by simpa [Option.join, Option.bind_eq_some] using v,mark⟩).2 rfl)

private theorem Issued.start (sel : Array Nat) :
    Issued ((Array.replicate p.code.size none).set! 0 (some (sel.map (Backing.entry p slots)))) := by
  have seed := (Issued.empty (n := p.code.size)).join (dst := 0) (initial (p := p) (slots := slots) sel)
  rw [fetch,Array.getElem?_replicate] at seed
  split at seed <;> exact seed

/-- At every projected instruction, repeating a successful split cannot
    confuse a retained descriptor from that site with either new child. -/
theorem atFresh (effects : EffectPlan) (table : SlotTable p) (wanted : Array Nat)
    (seen : (effects.backings table wanted).at? pc i = some b) : b.splits.Fresh pc := by
  dsimp only [EffectPlan.backings,Id.run,bind,pure] at seen
  split at seen
  · exact Issued.empty.fresh table _ seen
  · apply Issued.fresh _ table _ seen
    apply Issued.solve
    exact Issued.start _

end Vive.Core.Loops.SplitHistory
