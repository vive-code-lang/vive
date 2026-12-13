-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.IndexedSort.Calls
import ViveProofs.Libraries.IndexedSort.Model.Insertion

namespace ViveProofs.Libraries.IndexedSort

open Vive.Core Reference Library

def Order.flip (o : Order α) : Order α :=
  ⟨fun a b => o.le b a, o.refl, fun a b => o.trans b a⟩

theorem Sorted.step (h : Sorted o xs (j+1)) (next : o.le (xs j) (xs (j+1))) : Sorted o xs (j+2) := by
  intro a b le hi
  by_cases last : b = j+1
  · subst b
    by_cases same : a = j+1
    · subst a; exact o.refl _
    exact o.trans (h _ _ (by omega) (by omega)) next
  exact h a b le (by omega)

abbrev View.whole (v : View α) := v.base = 0 ∧ v.n = v.handle.length

variable {v : View α}

theorem View.first (h : v.whole) : (v.pos 1).toUInt64 = 1 := by simp [pos,h.1]
theorem View.zero (h : v.whole) : (v.pos 0).toUInt64 = 0 := by simp [pos,h.1]
theorem View.endpoint (h : v.whole) : (v.pos v.n).toUInt64 = v.handle.length.toUInt64 := by simp [pos,h.1,h.2]

namespace Direction

inductive Way where
  | ascending
  | descending
  | mixed

def code : Way → UInt64
  | .ascending => 0
  | .descending => 1
  | .mixed => 2

def Classified (o : Order α) (xs : Sequence α) (n : Nat) : Way → Prop
  | .ascending => Sorted o xs n
  | .descending => Sorted o.flip xs n
  | .mixed => True

/-- A direction scan reads adjacent elements through the resolved comparator.
    The slice receiver also supplies an ordering policy. -/
structure Scan (α : Type) where
  slot : Option Value
  n : Nat
  sized : n < UInt64.size
  order : Order α
  read : Sequence α
  mayRefuse : Prop

namespace Scan

def inputs (ctx : Option Value) : List Nat := if ctx.isSome then [0,1] else [0]
abbrev size (ctx : Option Value) := (inputs ctx).length

def args (v : Scan α) (ctx : Option Value) (b : Option Way) : Slots :=
  let tag := b.bind (word ∘ code)
  if ctx.isSome then #[v.slot,ctx,reg v.n,tag] else #[v.slot,reg v.n,tag]

def cmpArgs (v : Scan α) (ctx : Option Value) (i j : Nat) (r : Option UInt64) : Slots :=
  if ctx.isSome then #[v.slot,ctx,reg i,reg j,r.map Value.word] else #[v.slot,reg i,reg j,r.map Value.word]

def Compares (v : Scan α) (ctx : Option Value) (target : Target p) (pol : RunPolicy) (m : Memory) :=
  ∀ i j, i < v.n → j < v.n →
    ∃ fuel r, Returns p pol fuel (Machine.frame target.proc (v.cmpArgs ctx i j none)) m r.isSome (v.cmpArgs ctx i j r) m ∧
      match r with
      | none => v.mayRefuse
      | some x => Three v.order (v.read i) (v.read j) x

def result (v : Scan α) (ctx : Option Value) (m : Memory) : Post := fun ok out t =>
  ∃ b, ok = b.isSome ∧ out = args v ctx b ∧ t = m ∧
    match b with
    | none => v.mayRefuse
    | some way => Classified v.order v.read v.n way

private def entry (v : Scan α) (ctx : Option Value) (b : Bank) :=
  let b := b.set 0 v.slot
  let b := if ctx.isSome then b.set 1 ctx else b
  (b.set (size ctx) (reg v.n)).set (size ctx+1) none

private def state (v : Scan α) (ctx : Option Value) (i : Nat) (b : Bank) :=
  ((entry v ctx b).set (size ctx+2) (reg i)).set (size ctx+4) none

private abbrev PC (p : Checked) (pol : RunPolicy) (q : CheckedProc) (ctx : Option Value) :=
  At p pol q (size ctx+5)

private abbrev operands (ctx : Option Value) := inputs ctx ++ [size ctx+3,size ctx+2,size ctx+4]

variable {p : Checked} {q : CheckedProc} {pol : RunPolicy} {m : Memory} {ctx : Option Value}
  {v : Scan α} {s : Bank} {cmp : Target p}
  (g : Body q (directionBody (inputs ctx) cmp.name) 3) (a : v.Compares ctx cmp pol m)

include g in
private theorem refused (deny : v.mayRefuse) (same : Prefix (args v ctx none) (packed (size ctx+5) s)) :
    PC p pol q ctx 27 m s (result v ctx m) := At.finish (g.site 27) (args v ctx none) same ⟨none,rfl,rfl,rfl,deny⟩

include g a in
private theorem compare (site : q.code[pc]? = some (.step (.call cmp.name [] (operands ctx) []) yes 27))
    (inside : j+1 < v.n) (b : Bank)
    (pass : ∀ r, Three v.order (v.read j) (v.read (j+1)) r →
      PC p pol q ctx yes m (((state v ctx (j+1) b).set (size ctx+3) (reg j)).put (size ctx+4) r) (result v ctx m)) :
    PC p pol q ctx pc m ((state v ctx (j+1) b).set (size ctx+3) (reg j)) (result v ctx m) := by
  obtain ⟨_,r,ran,post⟩ := a j (j+1) (by omega) inside
  refine At.call cmp site (·.set (size ctx+4) (r.map Value.word)) ran (by cases ctx <;> rfl)
    (restore_set (by cases ctx <;> rfl)) ?_
  cases r with
  | none => exact refused g post (by cases ctx <;> rfl)
  | some r => exact pass r post

private def way (back : Bool) : Way := if back then .descending else .ascending

private theorem continues {back : Bool} (rel : Three o x y rank) (keep : rank ≠ if back then 0 else 2) :
    (if back then o.flip else o).le x y := by
  cases back
  · exact rel.left keep
  · exact rel.right keep

include g a in
private theorem ordered (back : Bool) {j : Nat} (pos : j+1 ≤ v.n)
    (sort : Sorted (if back then v.order.flip else v.order) v.read (j+1)) (b : Bank) :
    PC p pol q ctx (if back then 16 else 10) m (state v ctx (j+1) b) (result v ctx m) := by
  let start := if back then 16 else 10
  let stop := if back then 23 else 21
  let dir := back
  cases back
  all_goals
    refine At.lt (g.site start) (Nat.lt_of_le_of_lt pos v.sized) v.sized
      (by cases ctx <;> rfl) (by cases ctx <;> rfl) ?_ ?_
    · intro inside
      refine At.bin (g.site (start+1)) (dec j) (by cases ctx <;> rfl) ?_
      refine compare g a (g.site (start+2)) inside b ?_
      intro rank rel
      refine At.bin (g.site (start+3)) (inc (j+1)) (by cases ctx <;> rfl) ?_
      refine At.eq (g.site (start+4)) rank (by cases ctx <;> rfl) ?_ ?_
      · intro _
        refine At.set (g.site 25) 2 rfl ?_
        exact At.finish (g.site 26) (args v ctx (some .mixed)) (by cases ctx <;> rfl)
          ⟨some .mixed,rfl,rfl,rfl,True.intro⟩
      · intro keep
        refine At.drop (g.site (start-1)) rank (by cases ctx <;> rfl) ?_
        exact At.rebase (ordered dir inside (sort.step (continues (back := dir) rel keep))) (by cases ctx <;> rfl)
    · intro ended
      have count : v.n = j+1 := by omega
      refine At.set (g.site stop) (code (way dir)) rfl ?_
      exact At.finish (g.site (stop+1)) (args v ctx (some (way dir))) (by cases ctx <;> rfl)
        ⟨some (way dir),rfl,rfl,rfl,(show Sorted _ _ v.n from count.symm ▸ sort)⟩
termination_by v.n-j
decreasing_by all_goals omega

include g a in
/-- Until the first unequal pair, the prefix satisfies both orders. -/
private theorem undecided {j : Nat} (pos : j+1 ≤ v.n)
    (up : Sorted v.order v.read (j+1)) (down : Sorted v.order.flip v.read (j+1)) (b : Bank) :
    PC p pol q ctx 1 m (state v ctx (j+1) b) (result v ctx m) := by
  refine At.lt (g.site 1) (Nat.lt_of_le_of_lt pos v.sized) v.sized
    (by cases ctx <;> rfl) (by cases ctx <;> rfl) ?_ ?_
  · intro inside
    refine At.bin (g.site 2) (dec j) (by cases ctx <;> rfl) ?_
    refine compare g a (g.site 3) inside b ?_
    intro rank rel
    refine At.bin (g.site 4) (inc (j+1)) (by cases ctx <;> rfl) ?_
    refine At.eq (g.site 5) rank (by cases ctx <;> rfl) ?_ ?_
    · intro same
      obtain ⟨low,high⟩ := rel.equal same
      refine At.drop (g.site 6) rank (by cases ctx <;> rfl) (At.jump (g.site 7) ?_)
      exact At.rebase (undecided inside (up.step low) (down.step high)) (by cases ctx <;> rfl)
    · intro _
      refine At.zero (g.site 8) rank (by cases ctx <;> rfl) ?_ ?_
      · intro lower
        refine At.drop (g.site 9) rank (by cases ctx <;> rfl) ?_
        exact At.rebase (ordered g a false inside (up.step (rel.lower lower))) (by cases ctx <;> rfl)
      · intro higher
        refine At.drop (g.site 15) rank (by cases ctx <;> rfl) ?_
        exact At.rebase (ordered g a true inside (down.step (rel.right higher))) (by cases ctx <;> rfl)
  · intro stop
    have count : v.n = j+1 := by omega
    refine At.set (g.site 21) 0 rfl ?_
    exact At.finish (g.site 22) (args v ctx (some .ascending)) (by cases ctx <;> rfl)
      ⟨some .ascending,rfl,rfl,rfl,(show Sorted _ _ v.n from count.symm ▸ up)⟩
termination_by v.n-j
decreasing_by omega

include g a in
theorem run : Produces p pol (Machine.frame q (args v ctx none)) m (result v ctx m) := by
  refine Produces.start g (n := size ctx+5) (s := entry v ctx Bank.empty) ?_ (by cases ctx <;> rfl)
  refine At.set (g.site 0) 1 rfl ?_
  by_cases pos : 1 ≤ v.n
  · exact At.rebase (undecided g a (j := 0) pos .singleton .singleton) (by cases ctx <;> rfl)
  refine At.lt (g.site 1) (i := 1) (by decide) v.sized (by cases ctx <;> rfl) (by cases ctx <;> rfl) (by omega) ?_
  intro _
  refine At.set (g.site 21) 0 rfl ?_
  exact At.finish (g.site 22) (args v ctx (some .ascending)) (by cases ctx <;> rfl)
    ⟨some .ascending,rfl,rfl,rfl,fun _ _ _ high => by omega⟩

end Scan

def args (v : View α) (b : Option Way) : Slots := #[v.slot,reg (v.pos v.n),b.bind (word ∘ code)]

def result (v : View α) (before : Memory) : Post := fun ok out after =>
  ∃ b, ok = b.isSome ∧ out = args v b ∧ after = before ∧
    match b with
    | none => v.mayRefuse
    | some way => Classified v.order (v.read before) v.n way

theorem run (g : Kernel p q) (a : Access p pol g.h v) (ready : v.ready m) (whole : v.whole) :
    Produces p pol (Machine.frame g.h.direction.proc (args v none)) m (result v m) := by
  let s : Scan α := ⟨v.slot,v.n,v.sized,v.order,v.read m,v.mayRefuse⟩
  have pos (i : Nat) : v.pos i = i := by simp [View.pos,whole.1]
  have comparison : s.Compares none g.h.cmp pol m := by
    intro i j left right
    simpa [Scan.cmpArgs,View.cmpArgs,View.compared,s,pos] using a.cmp m i j ready left right
  have equal : args v = s.args none := by funext b; simp [Scan.args,args,s,pos]
  unfold result
  rw [equal]
  exact Scan.run (ctx := none) (cmp := g.h.cmp) g.direction comparison

end Direction

end ViveProofs.Libraries.IndexedSort
