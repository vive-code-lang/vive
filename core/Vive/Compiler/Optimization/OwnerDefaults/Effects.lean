-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Optimization.OwnerDefaults.Patch
import Vive.Core.Reference.Refusal

/-! Primitive execution under a change of allocation defaults. Every
    successful read sees the same word. A write removes that offset
    from the set of possible differences. -/
namespace Vive.Compiler.Optimization.OwnerDefaults
open Core Reference

inductive Together (r : α → β → Prop) : Result α → Result β → Prop where
  | error : Together r (.error e) (.error e)
  | ok (h : r a b) : Together r (.ok a) (.ok b)

theorem Together.same {r : α → α → Prop} (h : ∀ a, r a a) (x : Result α) : Together r x x := by
  cases x with
  | error _ => exact .error
  | ok x => exact .ok (h x)

theorem Together.map {r : α → β → Prop} {f : α → β} (h : ∀ a, r a (f a)) (x : Result α) : Together r x (x.map f) := by
  cases x with
  | error _ => exact .error
  | ok x => exact .ok (h x)

theorem Together.bind (h : Together r x y) (m : ∀ a b, r a b → Together s (f a) (g b)) :
    Together s (x >>= f) (y >>= g) := by
  cases h with
  | error => exact .error
  | ok h => exact m _ _ h

inductive Changes (g : Checked) (name : String) (pc : Nat) (stack : List Caller) : Slots → Slots → Prop
  | same : Changes g name pc stack s s
  | patch (safe : Patch.SafeAt d g ⟨name,pc,i,stack⟩) : Changes g name pc stack s (d.slots i s)

def Matches (g : Checked) (p : Site) (y n : Nat) (a b : Effect) :=
  a.ok = b.ok ∧ a.mem = b.mem ∧ Changes g p.name (if a.ok then y else n) p.stack a.slots b.slots

theorem Matches.same : Matches g p y n a a := ⟨rfl,rfl,.same⟩

variable {d : Patch} {p : Site} {s : Slots} {id : Nat}

theorem Patch.Permitted.yesNo (h : d.Permitted g (.pass [p.goto y,p.goto n])) (ok : Bool) :
    d.SafeAt g (p.goto (if ok then y else n)) := by
  cases ok <;> apply h.pass <;> simp

private theorem plain (v : Visibility.exposed p.visible op)
    (h : d.Permitted g (.pass ((Instr.successors (.step op y n)).map p.goto))) :
    Together (Matches g p y n) (runOp policy s m op) (runOp policy (d.slots p.owner s) m op) := by
  have eq := Visibility.primitive (edit := d.edit) (s := s) (policy := policy) (mem := m) v
  change runOp policy (d.slots p.owner s) m op = _ at eq
  rw [eq]
  cases run : runOp policy s m op with
  | error _ => exact .error
  | ok out =>
    have next := runOp_successor (yes := y) (no := n) run
    exact .ok ⟨rfl,rfl,.patch (h.pass (List.mem_map.mpr ⟨_,next,rfl⟩))⟩

private theorem drop (held : s[p.owner]? = some (some (.owner id d.before))) :
    runOp policy s m (.drop p.owner) = runOp policy (d.slots p.owner s) m (.drop p.owner) := by
  obtain ⟨old,new⟩ := Patch.live held
  simp only [runOp,old,new,bind,Except.bind,pure,Except.pure,release,d.size,Patch.replace]

private theorem move (held : s[p.owner]? = some (some (.owner id d.before)))
    (safe : d.SafeAt g {p with owner := j,pc := y}) :
    Together (Matches g p y n) (runOp policy s m (.move p.owner j))
      (runOp policy (d.slots p.owner s) m (.move p.owner j)) := by
  obtain ⟨old,new⟩ := Patch.live held
  simp only [runOp,old,new,bind,Except.bind,pure,Except.pure,Patch.replace]
  refine .ok ⟨rfl,rfl,?_⟩
  dsimp only
  rw [← d.install]
  exact .patch safe

private theorem length (held : s[p.owner]? = some (some (.owner id d.before)))
    (safe : j ≠ p.owner → d.SafeAt g (p.goto y)) :
    Together (Matches g p y n) (runOp policy s m (.len j p.owner))
      (runOp policy (d.slots p.owner s) m (.len j p.owner)) := by
  obtain ⟨old,new⟩ := Patch.live held
  simp only [runOp,readLength,old,new,bind,Except.bind,pure,Except.pure,d.size]
  refine .ok ⟨rfl,rfl,?_⟩
  dsimp only
  by_cases same : j = p.owner
  · subst j
    rw [Patch.replace]
    exact .same
  · rw [← Patch.word]
    exact .patch (safe same)

private theorem view (xs : Array UInt64) (i : Nat) : xs.toSubarray[i]? = xs[i]? := by
  have same : xs.toSubarray.size = xs.size := by simp [Array.toSubarray,Subarray.size]
  by_cases h : i < xs.size
  · have v : i < xs.toSubarray.size := by rw [same]; exact h
    rw [getElem?_pos xs.toSubarray _ v,getElem?_pos xs _ h]
    change some (xs.toSubarray.get ⟨_,v⟩) = _
    simp [Subarray.get,Array.toSubarray]
  · rw [getElem?_neg xs.toSubarray _ (by rw [same]; exact h),getElem?_neg xs _ h]

private theorem load (held : s[p.owner]? = some (some (.owner id d.before)))
    (safe : d.Permitted g (if d.before.size ≤ i.toNat then .pass [p.goto n] else .read i.toNat (p.goto y))) :
    Together (Matches g p y n) (runOp policy s m (.load j p.owner (.lit i)))
      (runOp policy (d.slots p.owner s) m (.load j p.owner (.lit i))) := by
  obtain ⟨old,new⟩ := Patch.live held
  simp only [runOp,readWords,readArg,old,new,bind,Except.bind,pure,Except.pure,view]
  split at safe
  · rename_i outside
    rw [getElem?_neg d.before i.toNat (by omega),getElem?_neg d.after i.toNat (by rw [d.size]; omega)]
    exact .ok ⟨rfl,rfl,.patch (safe.pass List.mem_cons_self)⟩
  · rename_i inside
    obtain ⟨same,next⟩ := safe.read
    rw [← same,getElem?_pos d.before i.toNat (by omega)]
    refine .ok ⟨rfl,rfl,?_⟩
    dsimp only
    rw [←Patch.word]
    exact .patch next

private theorem store (held : s[p.owner]? = some (some (.owner id d.before)))
    (safe : ∀ i, readArg s idx = .ok i →
      if d.before.size ≤ i.toNat then d.SafeAt g (p.goto n) else ∀ w, (d.write i.toNat w).SafeAt g (p.goto y)) :
    Together (Matches g p y n) (runOp policy s m (.store p.owner idx val))
      (runOp policy (d.slots p.owner s) m (.store p.owner idx val)) := by
  obtain ⟨old,new⟩ := Patch.live held
  simp only [runOp,old,new,bind,Except.bind,pure,Except.pure,d.size,Patch.readArg]
  cases r : readArg s idx with
  | error _ => exact .error
  | ok i =>
    cases readArg s val with
    | error _ => exact .error
    | ok w =>
      specialize safe i r
      dsimp only
      by_cases outside : d.before.size ≤ i.toNat
      · simp only [outside,↓reduceIte] at safe ⊢
        exact .ok ⟨rfl,rfl,.patch safe⟩
      · simp only [outside,↓reduceIte] at safe ⊢
        refine .ok ⟨rfl,rfl,?_⟩
        dsimp only
        rw [Patch.replace]
        change Changes g p.name y p.stack (s.set! p.owner (.some (.owner id (d.write i.toNat w).before)))
          (s.set! p.owner (.some (.owner id (d.write i.toNat w).after)))
        rw [← Patch.install]
        exact .patch (safe w)

theorem primitive (plan : operation g d.before.size p op y n = some a) (permitted : d.Permitted g a) :
    Together (Matches g p y n) (runOp policy s m op) (runOp policy (d.slots p.owner s) m op) := by
  by_cases unchanged : d.slots p.owner s = s
  · rw [unchanged]; exact Together.same (fun _ => Matches.same) _
  obtain ⟨id,held⟩ := Patch.held unchanged
  have fallback (op : Op) (selected : (if Visibility.exposed p.visible op then some (.pass ((Instr.successors (.step op y n)).map p.goto)) else none) = some a) :
      Together (Matches g p y n) (runOp policy s m op) (runOp policy (d.slots p.owner s) m op) := by
    split at selected
    · cases Option.some.inj selected; exact plain (by assumption) permitted
    · contradiction
  unfold operation Initialization.Flow.operation at plan
  dsimp only at plan
  split at plan
  · split at plan
    · rename_i eq
      rw [beq_iff_eq] at eq
      rw [eq,drop held]
      exact Together.same (fun _ => Matches.same) _
    · exact fallback _ plan
  · split at plan
    · rename_i eq
      rw [beq_iff_eq] at eq
      rw [eq]
      cases Option.some.inj plan
      exact move held (permitted.pass List.mem_cons_self)
    · exact fallback _ plan
  · split at plan
    · exact fallback _ plan
    · rename_i dst src eq
      simp at eq
      subst src
      apply length held
      intro ne
      simp only [beq_iff_eq,ne,↓reduceIte,Option.some.injEq] at plan
      subst a
      exact permitted.pass List.mem_cons_self
  · split at plan
    · exact fallback _ plan
    · rename_i dst src i eq
      simp at eq
      subst src
      apply load held
      split at plan <;> cases Option.some.inj plan <;> simp [*]
  · split at plan
    · exact fallback _ plan
    · rename_i dst i val eq
      simp at eq
      subst dst
      apply store held
      intro j read
      change Except.ok _ = Except.ok j at read
      cases Except.ok.inj read
      split at plan <;> cases Option.some.inj plan
      · rw [if_pos (by assumption)]
        exact permitted.pass List.mem_cons_self
      · rw [if_neg (by assumption)]
        exact fun _ => permitted.write
  · split at plan
    · rename_i eq
      rw [beq_iff_eq] at eq
      rw [eq]
      cases Option.some.inj plan
      apply store held
      intro i _
      split
      · exact permitted.yesNo false
      · exact fun _ => (permitted.yesNo true).write
    · exact fallback _ plan
  · exact .error
  · exact fallback _ plan

end Vive.Compiler.Optimization.OwnerDefaults
