-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Iteration.Cells.Window

/-! The observed callback sequence uses logical indices in the original
    caller view. Its length is bounded by both the requested range and
    the available bytes. -/
namespace Vive.Compiler.Correspondence.Iteration.Cells
open Core Reference Frame Frame.Order

variable {p : Order.Program} {r : Iteration.Range} {name : String} {d : Proc}
variable {policy : RunPolicy} {initial : Slots} {first : UInt64}

def key (first : UInt64) (v : Occurrence r p d policy initial name) := (first + v.offset).toNat

private theorem shifted (calls : List (Occurrence r p d policy initial name))
    (order : calls.map Occurrence.index = List.range' lo calls.length)
    (room : first.toNat + lo < 2^64) (host : extent < 2^64) (live : ∀ v ∈ calls, key first v < extent) :
    calls.map (key first) = List.range' (first.toNat + lo) calls.length := by
  induction calls generalizing lo with
  | nil => rfl
  | cons v vs ih =>
    simp only [List.map_cons,List.length_cons,List.range'_succ,List.cons.injEq] at order ⊢
    obtain ⟨at_,tail⟩ := order
    have e : v.offset.toNat = lo := at_
    have head : key first v = first.toNat + lo := by rw [key,UInt64.toNat_add,e,Nat.mod_eq_of_lt room]
    have inside := live v (List.mem_cons_self ..)
    rw [head] at inside
    exact ⟨head,by simpa only [Nat.add_assoc] using ih tail (by omega) (List.forall_mem_cons.mp live).2⟩

private theorem fits (xs : List Nat) (order : xs = List.range' lo xs.length) (live : ∀ i ∈ xs, i < size_) :
    xs.length ≤ size_-lo := by
  induction xs generalizing lo with
  | nil => simp
  | cons i xs ih =>
    simp only [List.length_cons,List.range'_succ,List.cons.injEq] at order ⊢
    have first := live i (List.mem_cons_self ..)
    have rest := ih order.2 (List.forall_mem_cons.mp live).2
    omega

structure Visits (layout : Layout) (worker : CheckedProc) (req : Request)
    (parent : ByteView) (calls : List (Occurrence r p d policy initial name)) : Prop where
  keys : calls.map (key req.first) = List.range' req.first.toNat calls.length
  requested : calls.length ≤ req.count.toNat
  available : calls.length ≤ parent.length - req.first.toNat
  cells : ∀ v ∈ calls, ∃ w, LoanAt layout worker parent (req.first+v.offset) v w

theorem Visits.serial (h : Visits l worker req view calls) (width : Nat) :
    ScopedTraversal.Visits width req.first.toNat calls.length (calls.map (key req.first)) := by
  rw [h.keys,List.range'_eq_map_range]
  exact .serial _ _

abbrev Visit (c : Certificate p n site name l) (d : Proc) (policy : RunPolicy) (initial : Slots) :=
  Occurrence (c.calls.range.watching name) p d policy initial name

private theorem visits (c : Certificate p initial.size site name l)
    (input : Inputs l initial req) (src : readByteView initial l.parent = .ok parent)
    (host : parent.length < 2^64) (calls : List (Visit c d policy initial))
    (ordered : calls.map Occurrence.index = List.range' 0 calls.length) (count : calls.length ≤ req.count.toNat) :
    Visits l c.worker req parent calls := by
  have cell (v : Visit c d policy initial) : ∃ w, LoanAt l c.worker parent (req.first+v.offset) v w :=
    c.positions.lends v c.found c.local_ input src
  have live : ∀ i ∈ calls.map (key req.first), i < parent.length := by
    intro i member
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp member
    obtain ⟨w,ok⟩ := cell v
    exact ok.inside
  have order := shifted calls ordered (first := req.first) req.first.toNat_lt host (fun v h => live _ (List.mem_map_of_mem h))
  refine ⟨order,count,?_,fun v _ => cell v⟩
  simpa only [List.length_map] using fits (lo := req.first.toNat) _ (by simpa using order) live

/-- The parent remains the caller's original view. Each activation
    uses the original count and lends a consecutive prefix of cells
    beginning at the original logical base. Exhaustion accounts for
    all requested cells. -/
structure Observed (c : Certificate p n site name l) (d : Proc) (policy : RunPolicy) (initial : Slots)
    (req : Request) (parent : ByteView) (slots : Slots) (events : List Event) (marks : List Mark) : Prop where
  retained : readByteView slots l.parent = .ok parent
  bounds : ∀ lo hi, .begin lo hi ∈ marks → lo = 0 ∧ hi = req.count.toNat
  activation : ∀ pre lo hi xs post, marks = pre ++ .begin lo hi :: xs ++ post → xs.all Mark.lap →
    ∃ calls : List (Visit c d policy initial), calls.map Occurrence.event = portion name events pre xs ∧
      Visits l c.worker req parent calls ∧ (post.head? = some .exhausted → calls.length = req.count.toNat)

theorem Certificate.observed (c : Certificate p n site name l) (width : initial.size = n)
    (input : Inputs l initial req) (src : readByteView initial l.parent = .ok parent) (host : parent.length < 2^64)
    (trace : Records (c.calls.range.watching name) p d policy initial pc s events marks) :
    Observed c d policy initial req parent s events marks := by
  subst n
  have bounds lo hi := c.positions.bounds (lo := lo) (hi := hi) rfl input trace
  obtain ⟨_,same,_⟩ := c.positions.before input (records_iff.mp ⟨_,trace⟩)
  refine ⟨by simpa [readByteView,liveAt,same] using src,bounds,?_⟩
  rintro pre lo hi xs post rfl laps
  obtain ⟨rfl,rfl⟩ := bounds lo hi (by simp)
  obtain ⟨calls,keys,events⟩ := (c.calls.valid.invocations rfl trace).during
  obtain ⟨_,ordered⟩ := c.calls.valid.follows trace
  obtain ⟨seq,total⟩ := ordered.ordered laps .binder
  rw [←keys,List.length_map] at seq total
  refine ⟨calls,events,visits c input src host calls seq total,?_⟩
  intro exhausted
  cases post with
  | nil => contradiction
  | cons head rest =>
    cases exhausted
    have exact_ := ordered.exactly laps .binder
    rw [←keys] at exact_
    simpa using congrArg List.length exact_

/-- The selected caller's execution and its lexical command history
    have the same ordered events. The callbacks in each activation
    are drawn directly from this common history. -/
theorem Certificate.returned (c : Certificate p q.decl.slots.length site name l) (order : Order.Valid p q)
    (arity : args.size = q.decl.args.length) (input : Inputs l (entrySlots q args) req)
    (src : readByteView (entrySlots q args) l.parent = .ok parent) (hostWidth : parent.length < 2^64)
    (execution : Provider.Execution p.graph policy oracle (Machine.frame q args) [] m host
      (.returned ok slots) final state) :
    let start := entrySlots q args
    ∃ pc i events marks, Order.Actual p.graph q policy start pc slots events ∧
      Records (c.calls.range.watching name) p q.decl policy start i slots events marks ∧
      p.script.forms[i]? = some (.halt ok) ∧ Observed c q.decl policy start req parent slots events marks := by
  obtain ⟨pc,i,events,marks,_,actual,trace,exit_,_⟩ := c.calls.returned order arity execution
  have width : (entrySlots q args).size = q.decl.slots.length := by simp [entrySlots,Proc.slots,arity]
  exact ⟨pc,i,events,marks,actual,trace,exit_,c.observed width input src hostWidth trace⟩

end Vive.Compiler.Correspondence.Iteration.Cells
