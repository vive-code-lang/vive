-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Packages.Resolution.Agreement

/-! A method table merges precisely when repeated default flags and
    bindings at each dispatch key agree. The condition depends only on
    the contributed rows, allowing reordering and repeated imports. -/
namespace ViveProofs.Packages.Resolution
open Vive.Core Vive.Compiler.Package

def Functional (p : α → β → Prop) := ∀ k v w, p k v → p k w → v = w

structure Compatible (raw : MethodTable) : Prop where
  defaults : ∀ n x y, (n,x) ∈ raw → (n,y) ∈ raw → x.hasDefault = y.hasDefault
  tuples : ∀ n, Functional (fun ts t => Published raw n (.tuple ts t))
  receivers : ∀ n, Functional (fun ty t => Published raw n (.receiver ty t))
  families : ∀ n, Functional (fun c f => Published raw n (.family c f))

theorem Catalog.compatible (h : Catalog raw table) : Compatible raw := by
  refine ⟨fun n x y a b => (h.agrees n x a).symm.trans (h.agrees n y b),?_,?_,?_⟩ <;>
    intro n k v w a b <;>
    have av := (h.stored n _).mpr a <;> have bw := (h.stored n _).mpr b <;>
    exact Option.some.inj (av.symm.trans bw)

theorem Compatible.restrict (h : Compatible raw) (smaller : subset ⊆ raw) : Compatible subset := by
  have issued {n b} (hit : Published subset n b) : Published raw n b := by
    obtain ⟨row,m,q⟩ := hit
    exact ⟨row,smaller m,q⟩
  exact ⟨fun n x y a b => h.defaults n x y (smaller a) (smaller b),
    fun n _ _ _ a b => h.tuples n _ _ _ (issued a) (issued b),
    fun n _ _ _ a b => h.receivers n _ _ _ (issued a) (issued b),
    fun n _ _ _ a b => h.families n _ _ _ (issued a) (issued b)⟩

private theorem yields {xs : List α} {step : α → β → Result (ForInStep β)} {P : β → Prop}
    (start : P initial) (advance : ∀ x ∈ xs, ∀ prev, P prev → ∃ next, step x prev = .ok (.yield next) ∧ P next) :
    ∃ next, forIn xs initial step = .ok next ∧ P next := by
  induction xs generalizing initial with
  | nil => exact ⟨_,rfl,start⟩
  | cons x xs ih =>
    obtain ⟨q,first,ok⟩ := advance x List.mem_cons_self _ start
    rw [List.forIn_cons,first]
    exact ih ok (fun y m => advance y (List.mem_cons_of_mem _ m))

private def Offers (P : α → β → Prop) (xs : List (α × β)) := ∀ k v, (k,v) ∈ xs → P k v

private theorem finish {run : Result α} (read : α → β) (P : β → Prop)
    (h : ∃ t, run = .ok t ∧ P (read t)) :
    ∃ out, (run >>= fun r => pure (read r)) = .ok out ∧ P out := by
  obtain ⟨t,done,valid⟩ := h
  rw [done]
  exact ⟨_,rfl,valid⟩

private theorem records [BEq α] [Hashable α] [LawfulBEq α] [BEq β] [LawfulBEq β] {P : α → β → Prop}
    (unique : Functional P) (a : Offers P old) (b : Offers P added) (n : String) :
    ∃ next, mergeTargets n old added = .ok next ∧ Offers P next := by
  unfold mergeTargets
  by_cases fast : added.tail.isEmpty && old.isEmpty
  · rw [if_pos fast]
    exact ⟨_,rfl,b⟩
  simp only [if_neg fast,pure_bind]
  refine finish TargetRows.rows (Offers P) (yields a ?_)
  rintro ⟨key,val⟩ mem prev ok
  dsimp only
  rw [(prev.get key).property]
  cases hit : prev.rows.lookup key with
  | some v =>
    cases unique _ _ _ (ok key v (lookup_mem hit)) (b key val mem)
    simp only [beq_self_eq_true,if_true,pure_bind]
    exact ⟨_,rfl,ok⟩
  | none =>
    refine ⟨_,rfl,fun k t out => ?_⟩
    rcases List.mem_cons.mp out with eq | m
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
      exact b _ _ mem
    · exact ok _ _ m

private structure Assembled (raw : MethodTable) (key : String) (row : ProcedureBindings) : Prop where
  source : ∃ r, (key,r) ∈ raw ∧ r.hasDefault = row.hasDefault
  offers : ∀ item, Offered row item → Published raw key item

private theorem authored (mem : (n,row) ∈ raw) : Assembled raw n row := ⟨⟨_,mem,rfl⟩,fun _ h => ⟨_,mem,h⟩⟩

private def Uses (raw state : MethodTable) := ∀ n r, (n,r) ∈ state → Assembled raw n r

private theorem selected {raw state : MethodTable} (inv : Uses raw state) (source : (n,b) ∈ raw) :
    Assembled raw n ((state.lookup n).getD {hasDefault := b.hasDefault}) := by
  cases row : state.lookup n with
  | none => exact ⟨⟨b,source,rfl⟩,by intro i; cases i <;> simp [Offered]⟩
  | some r => exact inv _ _ (lookup_mem row)

private theorem extend {raw state : MethodTable} (inv : Uses raw state) (after : Assembled raw key row) :
    Uses raw ((key,row) :: state.filter (·.1 != key)) := by
  intro n r hit
  rcases List.mem_cons.mp hit with eq | m
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    exact after
  exact inv _ _ (List.mem_filter.mp m).1

private theorem nested {P : α → Prop} {act : Result α} (done : ∃ t, act = .ok t ∧ P t) :
    ∃ t, (act >>= fun v => pure (ForInStep.yield v)) = .ok (.yield t) ∧ P t := by
  obtain ⟨_,found,ok⟩ := done
  rw [found]
  exact ⟨_,rfl,ok⟩

private theorem accepted {units : Images} (ok : Compatible (submitted units)) :
    ∃ out, mergeMethods units = .ok out ∧ Uses (submitted units) out := by
  unfold mergeMethods
  refine finish Methods.Rows.table (Uses (submitted units)) (yields (by intro n r m; cases m) ?_)
  intro u inside before inv
  refine nested (yields inv ?_)
  rintro ⟨n,row⟩ issued prev inv
  have src : (n,row) ∈ submitted units := List.mem_flatMap.mpr ⟨u,inside,issued⟩
  have a := selected inv src
  have b := authored src
  obtain ⟨r,m,eq⟩ := a.source
  have flag := eq.symm.trans (ok.defaults _ _ _ m src)
  obtain ⟨_,xs,ts⟩ := records (ok.tuples n) (fun k v => a.offers (.tuple k v)) (fun k v => b.offers (.tuple k v)) n
  obtain ⟨_,ys,rs⟩ := records (ok.receivers n) (fun k v => a.offers (.receiver k v)) (fun k v => b.offers (.receiver k v)) n
  obtain ⟨_,zs,fs⟩ := records (ok.families n) (fun k v => a.offers (.family k v)) (fun k v => b.offers (.family k v)) n
  dsimp only
  simp only [Methods.Rows.lookup,flag,beq_self_eq_true,if_true,pure_bind,xs,ys,zs,bind,Except.bind]
  refine ⟨_,rfl,extend inv ⟨b.source,?_⟩⟩
  intro item hit
  cases item <;> first | exact ts _ _ hit | exact rs _ _ hit | exact fs _ _ hit

theorem merge_iff (units : Images) : (∃ table, mergeMethods units = .ok table) ↔ Compatible (submitted units) :=
  ⟨fun ⟨_,done⟩ => (merged done).compatible,fun ok => (accepted ok).imp fun _ h => h.1⟩

private def reply (r : ProcInstance) (ready : Option ProcInstance) : Result ProcInstance :=
  ready.elim (.error s!"no implementation for '{r.spelling}'") .ok

private theorem response (t : MethodTable) (r : ProcInstance) :
    t.select r = reply r (t.select r).toOption := by
  unfold MethodTable.select MethodTable.choice ProcedureBindings.choose
  cases t.lookup r.name
  · rfl
  rename_i row
  by_cases def_ : row.hasDefault <;> simp only [def_,if_true,if_false]
  all_goals cases row.targets.lookup r.types <;> cases row.receiverTarget? r.types <;> cases row.familyTarget? r.types <;> rfl

theorem Catalog.equivalent (left : Catalog raw methods) (right : Catalog other t)
    (same : ∀ row, (r.name,row) ∈ raw ↔ (r.name,row) ∈ other) : methods.select r = t.select r := by
  rw [response methods,response t,←left.choose,←right.choose,choose_congr same (left.coherent r)]

/-- A subset of any successfully merged provider set still merges. -/
theorem subset (hit : mergeMethods units = .ok t) (sub : submitted more ⊆ submitted units) :
    ∃ table, mergeMethods more = .ok table :=
  (merge_iff _).mpr ((merged hit).compatible.restrict sub)

/-- Arbitrarily reordering or repeating contributions preserves success
    and every selection, including missing-implementation diagnostics. -/
theorem reordered (hit : mergeMethods units = .ok t) (same : ∀ row, row ∈ submitted units ↔ row ∈ submitted more) :
    ∃ table, mergeMethods more = .ok table ∧ ∀ r, table.select r = t.select r := by
  obtain ⟨out,ok⟩ := subset hit (fun {k} x => (same k).mpr x)
  exact ⟨out,ok,fun _ => (merged ok).equivalent (merged hit) (fun row => (same (_,row)).symm)⟩

theorem link_agreement (hit : link units = .ok g) (more : link other = .ok k)
    (same : ∀ u, u ∈ units ↔ u ∈ other) (r : ProcInstance) : g.methods.select r = k.methods.select r :=
  (linked hit).equivalent (linked more) (fun row => by simp only [submitted,List.mem_flatMap,same])

end ViveProofs.Packages.Resolution
