-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Cost.KeyRequests.Operands

/-! The source scan preserves input and instruction order up to the first rejected operand. Its length counts repeated occurrences before recipe sharing. -/
namespace ViveProofs.Cost.KeyRequests

open Vive.Core KeyLower KeyLower.Requests Result

/-- Ordered outcomes of reading the worker's key arguments. -/
def events (p : Checked) (i : ProcInstance) : List (Result Key) :=
  match p.procedure i.name with
  | .error why => [.error why]
  | .ok q =>
    if scans q then
      match operands q with
      | .error why => [.error why]
      | .ok ops => (ops.map fun x => argument q (q.decl.params.zip i.types) x.1 x.2).filter keepEvent
    else []

def Prefix (stream : List (Result Key)) (keys : List Key) : Option String → Prop
  | none => stream = keys.map Except.ok
  | some why => ∃ tail, stream = keys.map Except.ok ++ .error why :: tail

private def Accumulates (old : List Key) (stream : List (Result Key)) (out : Roots) :=
  Prefix (old.reverse.map Except.ok ++ stream) out.keys.reverse out.error?

private theorem halt {old : List Key} : Accumulates old (.error err::es) ⟨old,some err⟩ := ⟨es,rfl⟩

private theorem stop (h : Accumulates old first ⟨ys,some err⟩) : Accumulates old (first++rest) ⟨ys,some err⟩ := by
  obtain ⟨tail,e⟩ := h
  exact ⟨tail++rest,by rw [←List.append_assoc,e,List.append_assoc,List.cons_append]⟩

private theorem resume (h : Accumulates old first ⟨ys,none⟩) (g : Accumulates ys rest out) :
    Accumulates old (first++rest) out := by
  unfold Accumulates
  change old.reverse.map Except.ok ++ first = ys.reverse.map Except.ok at h
  rw [←List.append_assoc,h]
  exact g

private theorem collecting (q : CheckedProc) (binds : List (String × Ty)) (ops : List Operand) (old : List Key) :
    Accumulates old ((ops.map fun x=>argument q binds x.1 x.2).filter keepEvent) (collect q binds ops old) := by
  induction ops generalizing old with
  | nil => exact List.append_nil _
  | cons head tail ih =>
    obtain ⟨kind,slot⟩ := head
    simp only [List.map_cons,collect]
    cases argument q binds kind slot
    · exact halt
    rename_i key
    cases keep : key == (.compare,.word) || key == (.equal,.word)
    · simpa [keepEvent,keep,Accumulates,List.map_append] using ih (key::old)
    simpa [keepEvent,keep] using ih old

private theorem worker (qRead : p.procedure i.name = .ok q) (old : List Key) :
    Accumulates old (events p i) (body q i.types old) := by
  simp only [events,qRead,body,scans]
  split
  · cases operands q
    · exact halt
    simp only [Check.Ordinals.eq_direct]
    exact collecting ..
  exact List.append_nil _

private theorem gathering (p : Checked) (all : List ProcInstance) (old : List Key) :
    Accumulates old (all.flatMap (events p)) (gather p all old) := by
  induction all generalizing old with
  | nil => exact List.append_nil _
  | cons i rest ih =>
    simp only [List.flatMap_cons,gather,gather.visit]
    cases h : p.procedure i.name
    · simp only [events,h,List.singleton_append]
      exact halt
    rename_i q
    have last := worker h old
    dsimp only
    generalize body q i.types old = b at last ⊢
    obtain ⟨ys,err⟩ := b
    cases err
    · exact resume last (ih _)
    exact stop last

abbrev roots (p : Checked) (all : List ProcInstance) := (gather p all []).keys.reverse

theorem gathered (p : Checked) (all : List ProcInstance) :
    Prefix (all.flatMap (events p)) (roots p all) (gather p all []).error? := gathering p all []

private theorem events_iff (good : ∀ ev ∈ events p i, ev.isOk) :
    .ok key ∈ events p i ↔ Instantiates p i key := by
  unfold events at good ⊢
  unfold Instantiates
  cases h : p.procedure i.name <;> rw [h] at good
  · simp
  rename_i q
  simp only [Except.ok.injEq,exists_eq_left']
  by_cases seen : scans q
  · simp only [seen,if_true] at good ⊢
    cases pick : operands q
    · simp [pick,Except.isOk,Except.toBool] at good
    simp only [List.mem_filter,List.mem_map,operands_iff pick,argument_iff,and_comm]
  simp only [if_neg seen,List.not_mem_nil,false_iff]
  rintro ⟨_,_,site,_⟩
  exact seen site.source.scans

theorem roots_iff (ready : (gather p all []).error? = none) : key ∈ roots p all ↔ Direct p all key := by
  have same := gathered p all
  rw [ready] at same
  change all.flatMap (events p) = (roots p all).map Except.ok at same
  have good (i) (hi : i ∈ all) : ∀ ev ∈ events p i, ev.isOk := by
    intro ev mem
    have m : ev ∈ all.flatMap (events p) := List.mem_flatMap.mpr ⟨i,hi,mem⟩
    rw [same] at m
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp m
    rfl
  constructor
  · intro h
    have event : .ok key ∈ all.flatMap (events p) := by rw [same]; exact List.mem_map_of_mem h
    obtain ⟨i,hi,h⟩ := List.mem_flatMap.mp event
    exact ⟨i,hi,(events_iff (good i hi)).mp h⟩
  rintro ⟨i,hi,h⟩
  have event : .ok key ∈ all.flatMap (events p) := List.mem_flatMap.mpr ⟨i,hi,(events_iff (good i hi)).mpr h⟩
  rw [same] at event
  simpa using event

def width (p : Checked) (i : ProcInstance) :=
  match p.procedure i.name with
  | .error _ => 0
  | .ok q => q.code.size

private def size (es : List (Result Key)) := (es.filterMap Except.toOption).length

private theorem all_keys (ks : List Key) : size (ks.map Except.ok) = ks.length := by
  induction ks with
  | nil => rfl
  | cons k ks ih => simp [size,Except.toOption]

private theorem plus (es fs : List (Result Key)) : size (es++fs) = size es + size fs := by simp [size]

private theorem Prefix.length (h : Prefix stream keys error?) : keys.length ≤ size stream := by
  cases error?
  · rw [h,all_keys]; exact Nat.le_refl _
  obtain ⟨_,e⟩ := h
  rw [e,plus,all_keys]
  omega

private theorem worker_length (p : Checked) (i : ProcInstance) : size (events p i) ≤ width p i := by
  unfold events width
  cases p.procedure i.name
  · exact Nat.zero_le _
  rename_i q
  dsimp only
  split
  · cases h : operands q
    · exact Nat.zero_le _
    exact Nat.le_trans (List.length_filterMap_le ..) (Nat.le_trans (List.length_filter_le ..) (by simpa using operands_length h))
  exact Nat.zero_le _

theorem roots_length (p : Checked) (all : List ProcInstance) :
    (roots p all).length ≤ (all.map (width p)).sum := by
  apply Nat.le_trans (gathered p all).length
  induction all with
  | nil => exact Nat.zero_le _
  | cons i rest ih =>
    simp only [List.flatMap_cons,plus,List.map_cons,List.sum_cons]
    exact Nat.add_le_add (worker_length p i) ih

theorem Prefix.same (p : Prefix stream inputs err) (h : stream = ys.map Except.ok) :
    err = none ∧ inputs = ys := by
  cases err
  · refine ⟨rfl,?_⟩
    exact (List.map_inj_right (fun _ _ e=>Except.ok.inj e)).mp (p.symm.trans h)
  rename_i why
  obtain ⟨_,e⟩ := p
  have m : .error why ∈ stream := by rw [e]; simp
  simp [h] at m

private theorem failed_same (xs ys : List Key)
    (both : xs.map Except.ok ++ Except.error (e : String) :: as = ys.map Except.ok ++ Except.error f :: bs) :
    xs = ys ∧ e = f := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all
  | cons x xs ih =>
    cases ys with
    | nil => simp at both
    | cons y ys =>
      obtain ⟨head,tail⟩ := List.cons.inj both
      cases Except.ok.inj head
      obtain ⟨rfl,rfl⟩ := ih _ tail
      exact ⟨rfl,rfl⟩

private theorem Prefix.unique (a : Prefix stream xs e) (b : Prefix stream ys f) : xs = ys ∧ e = f := by
  cases f
  · obtain ⟨rfl,rfl⟩ := a.same b
    exact ⟨rfl,rfl⟩
  cases e
  · cases (b.same a).1
  obtain ⟨_,eq_⟩ := a
  obtain ⟨_,other⟩ := b
  obtain ⟨rfl,rfl⟩ := failed_same _ _ (eq_.symm.trans other)
  exact ⟨rfl,rfl⟩

/-- Revisions that preserve the inspected declarations and their
    operand outcomes issue identical keys, including any diagnostic. -/
theorem requests_congr (types : p.records = q.records) (reads : ∀ i ∈ all, events p i = events q i) :
    requests p all = requests q all := by
  have same : all.flatMap (events p) = all.flatMap (events q) := congrArg List.flatten (List.map_congr_left reads)
  have b := gathered q all
  rw [←same] at b
  have ⟨keys,reason⟩ := (gathered p all).unique b
  have eq_ : gather p all [] = gather q all [] := by
    have cast (x y : Roots) (ks : x.keys = y.keys) (es : x.error? = y.error?) : x = y := by
      cases x; cases y; cases ks; cases es; rfl
    exact cast _ _ (List.reverse_inj.mp keys) reason
  rw [requests,requests,eq_,types]

private theorem Prefix.mem (h : Prefix es ks error?) (m : key ∈ ks) : .ok key ∈ es := by
  cases error?
  · rw [h]; exact List.mem_map_of_mem m
  obtain ⟨_,e⟩ := h
  rw [e]
  exact List.mem_append_left _ (List.mem_map_of_mem m)

/-- Recover a physical source row and its substituted operand type,
    including rows emitted before a later operand failed. -/
theorem origin (h : key ∈ roots p all) :
    ∃ i ∈ all, ∃ q, p.procedure i.name = .ok q ∧
      ∃ rows, q.reachable = .ok rows ∧ ∃ ins pc op, (ins,pc) ∈ rows ∧ keyOperand? ins = some op ∧
        Parameter q (q.decl.params.zip i.types) op key := by
  obtain ⟨i,hi,ev⟩ := List.mem_flatMap.mp ((gathered p all).mem h)
  unfold events at ev
  cases pick : p.procedure i.name <;> simp only [pick] at ev
  · simp at ev
  rename_i q
  split at ev <;> try contradiction
  rw [operands_eq] at ev
  cases reached : q.reachable <;> simp only [reached,Except.map] at ev
  · simp at ev
  obtain ⟨op,inside,yes⟩ := List.mem_map.mp (List.mem_filter.mp ev).1
  obtain ⟨⟨ins,pc⟩,member,at_⟩ := List.mem_filterMap.mp inside
  exact ⟨i,hi,_,pick,_,reached,ins,pc,op,member,worker_operand at_,(argument_iff ..).mp yes⟩

end ViveProofs.Cost.KeyRequests
