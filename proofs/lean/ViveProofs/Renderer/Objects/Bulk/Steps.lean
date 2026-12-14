-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Objects.Bulk.Path

namespace ViveProofs.Renderer.Objects.Bulk
open Vive.C.Objects Vive.C.Objects.Bulk Machine
variable (p : Pair h c)

/-- Before a shortcut, only a redirected edge can change the label. -/
inductive Aligned : Frame → Frame → Prop where
  | same : Aligned f f
  | entry : Aligned ⟨p.label,s,m⟩ ⟨p.gate.header,s,m⟩

inductive Next : Status → Status → Prop where
  | same : Next out out
  | entry : Next (.running ⟨p.label,s,m⟩) (.running ⟨p.gate.header,s,m⟩)

private abbrev perform (w : Code) (base : Bases) (f : Frame) (stmt : Option Group.Statement) :=
  (Group.perform id (fun _ => none) base w f [] stmt).visible

private theorem ordinary (site : Site p.label p.gate.header a b) (plain : Plain b) :
    Next p (perform h base f a) (perform c base f b) := by
  cases site with
  | same =>
    cases a with
    | none => exact .same
    | some stmt =>
      cases stmt with
      | fault | call => contradiction
      | atom b =>
        simp only [perform,Group.perform,id_eq,p.vars]
        cases (b.eval c.worker.vars f.slots f.heap base).getD .undefined <;> exact .same
      | local_ b =>
        simp only [perform,Group.perform,id_eq,p.vars,List.map_nil]
        cases b.eval c.worker.vars f.slots [] base f.heap <;> exact .same
  | jump => exact .entry
  | assign dst expr =>
    simp only [perform,Group.perform,id_eq,p.vars,Block.eval,bind,Option.bind]
    cases expr.eval (lookup c.worker.vars f.slots) with
    | none => exact .same
    | some n =>
      dsimp only
      cases put c.worker.vars f.slots dst n.val with
      | none => exact .same
      | some _ => exact .entry

variable (fold : Bool)

theorem shared (safe : Safe p base temps f) : Next p (Bulk.step h fold base f) (coldStep c base f) := by
  have neq : f.label ≠ p.label := by
    intro eq
    exact safe.2.1 1 (by simp [Bulk.cold,iterate,coldStep,Group.step,Group.perform,Group.Next.visible,eq,p.cold])
  simp only [Bulk.step,p.parsed,if_neg neq]
  exact ordinary p (p.site _ neq) (p.plain _)

theorem visible (private_ : ∀ i ∈ temps, arity ≤ i) (agree : Outside temps s t) : Same arity s t :=
  fun i hi => agree i (fun member => Nat.not_le.mpr hi (private_ i member))

theorem enter (safe : Safe p base temps ⟨p.gate.header,s,m⟩) :
    Bulk.step h fold base ⟨p.label,s,m⟩ = .running ⟨p.gate.header,s,m⟩ ∨
    ∃ a b mem, Bulk.step h fold base ⟨p.label,s,m⟩ = .running ⟨p.gate.finish,a,mem⟩ ∧
      Path c base ⟨p.gate.header,s,m⟩ ⟨p.gate.finish,b,mem⟩ ∧ Outside temps a b := by
  rcases safe.2.2 0 _ rfl rfl fold p.label with skip | ⟨a,b,mem,hit,path,agree⟩
  · exact .inl (by simp [Bulk.step,p.parsed,p.vars,skip])
  · exact .inr ⟨a,b,mem,by simp [Bulk.step,p.parsed,p.vars,hit],path,agree⟩

include p in
private theorem tailStep (hit : Group.lookup h label = some (.atom b)) :
    Bulk.step h fold base ⟨label,s,m⟩ = (b.eval h.worker.vars s m base).getD .undefined := by
  have neq : label ≠ p.label := by intro eq; rw [eq,p.absent] at hit; cases hit
  simp only [Bulk.step,p.parsed,if_neg neq]
  exact atom_step hit

/-- A reached hot prefix has the same heap and slots as a reached cold
    prefix, except for the private temporaries after a complete transfer. -/
inductive Matched (temps : List Nat) : Status → Status → Prop where
  | pending (same : Outside temps s t) : Matched temps (.running ⟨a,s,m⟩) (.running ⟨b,t,m⟩)
  | returned (same : Outside temps s t) : Matched temps (.returned ok s m) (.returned ok t m)

private theorem get_same (same : Outside temps s t) (ok : kept c temps a) :
    Machine.get c.worker.vars s a = Machine.get c.worker.vars t a := by
  unfold kept at ok
  cases home : Machine.index c.worker.vars a <;> simp [home] at ok
  simp [Machine.get,home,same _ ok]

private theorem value_same (same : Outside temps s t) (ok : readsKept c temps e) :
    e.eval (lookup c.worker.vars s) = e.eval (lookup c.worker.vars t) := by
  induction e <;> try contradiction
  case literal => rfl
  case load a =>
    unfold readsKept at ok
    split at ok <;> try contradiction
    all_goals simp_all [Vive.C.Scalar.Expr.eval,lookup,scalar,descriptor,get_same same ok]
  case cast t x ih | unary t x ih => simp only [Vive.C.Scalar.Expr.eval,ih ok]
  case binary op x y hx hy =>
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp ok
    simp only [Vive.C.Scalar.Expr.eval,hx a,hy b]
  case wordSelect test x y ht hx hy =>
    simp only [readsKept,Bool.and_eq_true] at ok
    simp only [Vive.C.Scalar.Expr.eval,ht ok.1.1,hx ok.1.2,hy ok.2]

private theorem put_same (outside : Outside temps s t)
    (slot : kept c temps dst) (write : put c.worker.vars t dst v = some b) :
    ∃ a, put c.worker.vars s dst v = some a ∧ Outside temps a b := by
  unfold kept at slot
  cases home : Machine.index c.worker.vars dst <;> simp [home] at slot
  rename_i i
  cases kind : numeric c.worker.vars dst <;> simp [put,kind,Machine.set,home,guard] at write
  rename_i ty
  by_cases inside : i < t.size <;> simp [inside,failure] at write
  subst b
  have ok : i < s.size := by
    have hit : s[i]? = some t[i] := by simpa [inside] using outside i slot
    exact (Array.getElem?_eq_some_iff.mp hit).1
  refine ⟨s.set! i (some (converted ty v)),by simp [put,kind,Machine.set,home,guard,ok],?_⟩
  intro j other
  by_cases eq : i = j
  · subst j; simp [Array.set!_eq_setIfInBounds,ok,inside]
  · simpa [Array.set!_eq_setIfInBounds,Array.setIfInBounds,ok,inside,eq] using outside j other

/-- Replies run in lockstep even when private loads were skipped. -/
theorem tail (path : reply h c temps label depth) (safe : Safe p base temps ⟨label,t,m⟩)
    (agree : Outside temps s t) (n) :
    Matched temps (Bulk.execute h fold base n ⟨label,s,m⟩) (Bulk.cold c base n ⟨label,t,m⟩) := by
  induction n generalizing label depth s t with
  | zero => exact .pending agree
  | succ n ih =>
    cases depth with
    | zero => contradiction
    | succ depth =>
      rw [reply] at path
      split at path <;> try contradiction
      rename_i b hit
      obtain ⟨hot,ok⟩ := Bool.and_eq_true_iff.mp path
      have hsite := tailStep p fold (base := base) (s := s) (m := m) (of_decide_eq_true hot)
      have csite := atom_step (base := base) (f := ⟨label,t,m⟩) hit
      rw [p.vars] at hsite
      cases b <;> try contradiction
      case ret flag =>
        simp only [Bulk.execute,Bulk.cold,iterate,hsite,csite,Block.eval,Option.getD_some]
        exact .returned agree
      case jump next =>
        have later : Safe p base temps ⟨next,t,m⟩ := safe.after (k := 1) (by simp [Bulk.cold,iterate,csite,Block.eval])
        simpa [Bulk.execute,Bulk.cold,iterate,hsite,csite,Block.eval] using ih ok later agree
      case assign dst x next =>
        simp only [Bool.and_eq_true] at ok
        have defined := safe.2.1 1
        simp only [Bulk.cold,iterate,csite,Block.eval] at defined
        cases value : x.eval (lookup c.worker.vars t) <;> simp [value] at defined
        rename_i v
        cases write : put c.worker.vars t dst v.val <;> simp [write] at defined
        rename_i y
        have same := (value_same agree ok.1.2).trans value
        obtain ⟨z,stored,equal⟩ := put_same agree ok.1.1 write
        have later : Safe p base temps ⟨next,y,m⟩ := safe.after (k := 1)
          (by simp [Bulk.cold,iterate,csite,Block.eval,value,write])
        simpa [Bulk.execute,Bulk.cold,iterate,hsite,csite,Block.eval,value,write,same,stored] using ih ok.2 later equal

theorem ordinaryStep (safe : Safe p base temps f) :
    (∃ x y, Bulk.step h fold base f = .running x ∧ coldStep c base f = .running y ∧
      Aligned p x y ∧ Safe p base temps y) ∨
    ∃ ok s m, Bulk.step h fold base f = .returned ok s m ∧ coldStep c base f = .returned ok s m := by
  have rel := shared p fold safe
  have go : ∀ y, coldStep c base f = .running y → Safe p base temps y := by
    intro y e
    exact safe.after (k := 1) (by simp [Bulk.cold,iterate,e])
  have defined : coldStep c base f ≠ .undefined := fun eq => safe.2.1 1 (by simp [Bulk.cold,iterate,eq])
  have normal : ∀ s m, coldStep c base f ≠ .fault s m := fun _ _ => step_noFault p
  generalize Bulk.step h fold base f = x at *
  generalize coldStep c base f = y at *
  cases rel with
  | entry => exact .inl ⟨_,_,rfl,rfl,.entry,go _ rfl⟩
  | same =>
    cases x with
    | running => exact .inl ⟨_,_,rfl,rfl,.same,go _ rfl⟩
    | returned => exact .inr ⟨_,_,_,rfl,rfl⟩
    | fault => exact (normal _ _ rfl).elim
    | undefined => exact (defined rfl).elim

end ViveProofs.Renderer.Objects.Bulk
