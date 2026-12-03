-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Cost.Liveness.Positions

/-! Interpret each scoped-position bit as a witness path. Joins
    preserve the union of occupancies, so each present bit has a
    path even when several bits require different paths. -/
namespace ViveProofs.Cost.Liveness.Positions

open Vive.Core Check.LoanLiveness Check.LoanLiveness.Positions
open Vive.Analysis.Worklist (Run)
open Bits (Subset)

/-- A jump has an empty effect. A step retains the distinct effects
    of the success edge and the enabled refusal edge. -/
def exits (c : Projection) (pc : Nat) : List (Nat × Edge) :=
  let u := c.info[pc]!
  match c.code[pc]! with
  | .jump dst => [(dst,{})]
  | .step op yes no => if c.can op then [(no,u.no),(yes,u.yes)] else [(yes,u.yes)]
  | _ => []

private theorem emits (c : Projection) (pc bits : Nat) :
    c.send pc bits [] = (exits c pc).map fun (dst,e) => (dst,after c.mask bits e) := by
  unfold Projection.send exits
  cases c.code[pc]! with
  | jump _ => simp [after,without]
  | step op _ _ => cases h : c.can op <;> simp [h]
  | ret _ | fault => rfl

theorem emits_iff (c : Projection) (pc bits dst x : Nat) :
    (dst,x) ∈ c.send pc bits [] ↔ ∃ e, (dst,e) ∈ exits c pc ∧ x = after c.mask bits e := by
  rw [emits,List.mem_map]
  constructor
  · rintro ⟨⟨j,e⟩,m,h⟩
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    exact ⟨e,m,rfl⟩
  · rintro ⟨e,m,rfl⟩
    exact ⟨(dst,e),m,rfl⟩

inductive Path (c : Projection) (d : Proc) : Nat → Nat → Prop where
  | enter : Path c d 0 (entry d c.mask)
  | move (src : Path c d pc bits) (edge : (dst,e) ∈ exits c pc) : Path c d dst (after c.mask bits e)

variable {c : Projection} {d : Proc} {pc bits i : Nat} {s : Table}

theorem Path.within (p : Path c d pc bits) : Subset bits c.mask := by
  induction p with
  | enter => exact entry_sub _ _
  | move _ _ ih =>
    intro i hit
    rcases (after_iff ..).mp hit with ⟨old,_⟩ | ⟨selected,_⟩
    · exact ih _ old
    · exact selected

def present (c : Projection) (d : Proc) (pc i : Nat) := ∃ bits, Path c d pc bits ∧ bits.testBit i

def Holds (s : Table) (pc bits : Nat) := pc < s.size ∧ s[pc]! = some bits

def Contains (s : Table) (x : Arrival) := ∃ v, Holds s x.1 v ∧ Subset x.2 v

private theorem Contains.weaken (h : Contains s (pc,bits)) (smaller : Subset x bits) :
    Contains s (pc,x) := by
  obtain ⟨v,has,le⟩ := h
  exact ⟨v,has,smaller.trans le⟩

private structure Witness (c : Projection) (d : Proc) (x : Arrival) : Prop where
  reached : ∃ v, Path c d x.1 v
  present : ∀ i, x.2.testBit i → Positions.present c d x.1 i

private theorem Witness.follow (h : Witness c d (pc,bits)) (e : y ∈ c.send pc bits []) : Witness c d y := by
  rcases y with ⟨dst,flags⟩
  obtain ⟨edge,here,rfl⟩ := (emits_iff ..).mp e
  obtain ⟨_,path⟩ := h.reached
  refine ⟨⟨_,.move path here⟩,fun i hit => ?_⟩
  rcases (after_iff ..).mp hit with ⟨old,keep⟩ | generated
  · obtain ⟨_,prev,alive⟩ := h.present i old
    exact ⟨_,.move prev here,(after_iff ..).mpr (.inl ⟨alive,keep⟩)⟩
  exact ⟨_,.move path here,(after_iff ..).mpr (.inr generated)⟩

private def offered (s : Table) (todo : List Arrival) (x : Arrival) := Contains s x ∨ x ∈ todo

/-- Every bit already offered to the reader has a path witness. At
    every edge from a stored state its output is in the table or is
    waiting on the pending list. -/
private structure Invariant (c : Projection) (d : Proc) (s : Table) (todo : List Arrival) : Prop where
  holds : ∀ pc bits, Holds s pc bits → Witness c d (pc,bits)
  pending : ∀ x ∈ todo, Witness c d x
  entry : offered s todo (initial c d)
  emitted : ∀ pc bits, Holds s pc bits → ∀ y ∈ c.send pc bits [], offered s todo y

private theorem start : Invariant c d (empty c) [initial c d] := by
  have vacant (i b) (h : Holds (empty c) i b) : False := by
    obtain ⟨ok,hit⟩ := h
    have hi : i < c.code.size := by simpa [empty] using ok
    simp [empty,getElem!_def,Array.getElem?_replicate,hi] at hit
  exact ⟨fun i b h => (vacant i b h).elim,List.forall_mem_singleton.mpr
    ⟨⟨_,.enter⟩,fun _ bit => ⟨_,.enter,bit⟩⟩,.inr List.mem_cons_self,fun i b h => (vacant i b h).elim⟩

private theorem Invariant.skip (h : Invariant c d s (x :: rest)) (got : Contains s x) :
    Invariant c d s rest := by
  have move (y) (held : offered s (x :: rest) y) : offered s rest y := by
    rcases held with done|mem
    · exact .inl done
    rcases List.mem_cons.mp mem with rfl|other
    · exact .inl got
    · exact .inr other
  exact ⟨h.holds,(List.forall_mem_cons.mp h.pending).2,move _ h.entry,fun i b e y hy => move y (h.emitted i b e y hy)⟩

private def merge (s : Table) (pc bits : Nat) := s[pc]!.getD 0 ||| bits

private theorem sub (s : Table) (pc bits) : Subset bits (merge s pc bits) := by
  intro i hit
  simp [merge,hit]

private theorem Invariant.combined (h : Invariant c d s ((pc,bits)::rest)) (hi : pc < s.size) :
    Witness c d (pc,merge s pc bits) := by
  have first := h.pending _ List.mem_cons_self
  refine ⟨first.reached,fun i hit => ?_⟩
  simp only [merge,Nat.testBit_or,Bool.or_eq_true] at hit
  rcases hit with prev|fresh
  · cases eq : s[pc]! with
    | none => simp [eq] at prev
    | some b => exact (h.holds pc b ⟨hi,eq⟩).present i (by simpa [eq] using prev)
  exact first.present i fresh

private theorem Invariant.send (h : Invariant c d s ((pc,bits)::rest)) (hi : pc < s.size) :
    let value := merge s pc bits
    Invariant c d (s.set! pc (some value)) (c.send pc value [] ++ rest) := by
  let value := merge s pc bits
  let next := s.set! pc (some value)
  let sent_ := c.send pc value []
  have seen := h.combined hi
  have put_ : Holds next pc value := ⟨by simpa [next] using hi,put _ _ _ hi⟩
  have holds (j x : Nat) (diff : j ≠ pc) : Holds next j x ↔ Holds s j x := by
    unfold Holds
    rw [show next[j]! = s[j]! from other _ _ _ _ diff]
    simp [next]
  have increase (j b : Nat) (had : Holds s j b) : Contains next (j,b) := by
    by_cases eq : j = pc
    · subst j
      refine ⟨value,put_,fun i hit => ?_⟩
      simp [value,merge,had.2,hit]
    exact ⟨b,(holds j b eq).mpr had,Subset.refl _⟩
  have move (y) (offered_ : offered s ((pc,bits)::rest) y) : offered next (sent_ ++ rest) y := by
    rcases offered_ with ⟨v,stored,le⟩|mem
    · exact .inl ((increase y.1 v stored).weaken le)
    rcases List.mem_cons.mp mem with rfl|tail
    · exact .inl ⟨value,put_,sub _ _ _⟩
    · exact .inr (List.mem_append_right _ tail)
  have pending : ∀ y ∈ sent_ ++ rest, Witness c d y :=
    List.forall_mem_append.mpr ⟨fun _ e => seen.follow e,(List.forall_mem_cons.mp h.pending).2⟩
  refine ⟨?_,pending,move _ h.entry,?_⟩
  · intro j b had
    by_cases eq : j = pc
    · subst j
      have := Option.some.inj (put_.2.symm.trans had.2)
      exact this ▸ seen
    exact h.holds j b ((holds _ _ eq).mp had)
  · intro j b had y mem
    by_cases eq : j = pc
    · subst j
      have same := Option.some.inj (put_.2.symm.trans had.2)
      subst b
      exact .inr (List.mem_append_left _ mem)
    exact move _ (h.emitted _ _ ((holds _ _ eq).mp had) _ mem)

private theorem Invariant.next (h : Invariant c d s (x :: rest)) (hi : x.1 < s.size)
    (eq : visit c x rest s = .ok (todo,out)) : Invariant c d out todo := by
  rcases x with ⟨pc,bits⟩
  let value := merge s pc bits
  change Except.ok (if s[pc]! == some value then (rest,s) else
    (c.send pc value rest,s.set! pc (some value))) = .ok (todo,out) at eq
  by_cases steady : s[pc]! = some value
  · simp only [beq_iff_eq,if_pos steady,Except.ok.injEq,Prod.mk.injEq] at eq
    obtain ⟨rfl,rfl⟩ := eq
    exact h.skip ⟨value,⟨hi,steady⟩,sub _ _ _⟩
  simp only [beq_iff_eq,if_neg steady,Except.ok.injEq,Prod.mk.injEq] at eq
  obtain ⟨rfl,rfl⟩ := eq
  rw [sent]
  exact h.send hi

private theorem finish (run : Run (visit c) todo s xs out) (inv : Invariant c d s todo)
    (all : ∀ v ∈ xs, v.input.1 < v.state.size) (end_ : out = .ok final) : Invariant c d final [] := by
  induction run with
  | empty => cases end_; exact inv
  | failed _ => contradiction
  | step eq _ ih =>
    obtain ⟨first,rest⟩ := List.forall_mem_cons.mp all
    exact ih (inv.next first eq) rest end_

private theorem mono (h : Subset x y) : Subset (after mask x e) (after mask y e) := by
  intro i hit
  rw [after_iff] at hit ⊢
  rcases hit with ⟨a,b⟩|added
  · exact .inl ⟨h i a,b⟩
  exact .inr added

private theorem Invariant.includes (h : Invariant c d s []) (p : Path c d pc bits) : Contains s (pc,bits) := by
  induction p with
  | enter => exact h.entry.resolve_right (by simp)
  | @move src curr dst edge _ e ih =>
    obtain ⟨v,here,wider⟩ := ih
    have item := (emits_iff c src v dst _).mpr ⟨edge,e,rfl⟩
    have offered_ := h.emitted _ _ here _ item
    exact (offered_.resolve_right (by simp)).weaken (mono wider)

private theorem settled (h : Certificate c d width xs) : Invariant c d (c.solve d) [] := by
  apply finish h.trace start _ rfl
  intro v hv
  obtain ⟨state_,all⟩ := h.fronts v hv
  rw [state_.1]
  exact (all _ List.mem_cons_self).1

/-- A visited site is precisely the endpoint of some feasible path
    from instruction zero, including paths with no scoped positions. -/
theorem Certificate.reached_iff (h : Certificate c d width xs) :
    (∃ b, Holds (c.solve d) pc b) ↔ ∃ b, Path c d pc b := by
  have inv := settled h
  constructor
  · rintro ⟨b,stored⟩
    exact (inv.holds pc b stored).reached
  rintro ⟨b,path⟩
  obtain ⟨v,stored,_⟩ := inv.includes path
  exact ⟨v,stored⟩

/-- A set bit in the joint result has a single witness path. Each
    path propagates entry occupancies and per-edge writes and kills. -/
theorem Certificate.present_iff (h : Certificate c d width xs) (here : pc < c.code.size) :
    ((c.solve d)[pc]!.getD 0).testBit i ↔ present c d pc i := by
  have inv := settled h
  constructor
  · intro hit
    cases eq : (c.solve d)[pc]! with
    | none => simp [eq] at hit
    | some b =>
      exact (inv.holds pc b ⟨h.solution.1.symm ▸ here,eq⟩).present i (by simpa [eq] using hit)
  rintro ⟨b,path,flag⟩
  obtain ⟨v,stored,wider⟩ := inv.includes path
  rw [stored.2]
  exact wider _ flag

/-- The effective read includes a scoped position precisely when
    some incoming path holds that position. -/
theorem positioned_iff {a : Input} (ok : Liveness.Ready a.problem a.width) (pc_ : pc < a.code.size) :
    a.positioned[pc]!.read.testBit i ↔ a.raw[pc]!.read.testBit i ∨ present (projection a) a.decl pc i := by
  have ready := projection_ready ok (by omega)
  have raw : pc < a.raw.size := (a.info_size.symm.trans ok.widths).symm ▸ pc_
  rcases applied ok ready.entry with ⟨skip,same⟩|⟨_,same,xs,c⟩
  · rw [same]
    constructor
    · exact Or.inl
    rintro (read|⟨b,path,hit⟩)
    · exact read
    have := path.within i hit
    simp [skip] at this
  rw [same,←c.present_iff pc_]
  have valid : pc < (recorded (projection a) a.decl).size := by simpa [recorded,projection] using raw
  rw [getElem!_pos _ pc valid,getElem!_pos _ pc raw]
  simp [recorded,projection]

/-- The read mask used as a root by the backward solve. -/
theorem root_iff {a : Input} (ok : Liveness.Ready a.problem a.width) (pc_ : pc < a.code.size) :
    a.problem.info[pc]!.read.testBit i ↔
      (a.raw[pc]!.read.testBit i ∨ present (projection a) a.decl pc i) ∧ a.tracked.testBit i := by
  rw [←positioned_iff ok pc_]
  have valid : pc < a.problem.info.size := ok.widths.symm ▸ pc_
  have prior : pc < a.positioned.size := by simpa [a.narrowed] using valid
  rw [getElem!_pos _ pc valid,getElem!_pos _ pc prior]
  simp [a.narrowed,Uses.narrow]

end ViveProofs.Cost.Liveness.Positions
