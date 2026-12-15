-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Analysis.Reachable.Certify
import Vive.Compiler.Correspondence.Iteration.Cells.Coordinates
import Vive.Compiler.Correspondence.Iteration.Cells.Parents

/-! Recognize callbacks that lend one byte of the original parent
    and pass the logical index as a separate public argument. -/
namespace Vive.Compiler.Correspondence.Iteration.Cells
open Core Reference Frame Frame.Order Analysis.Reachable

structure Layout where
  base : Nat
  count : Nat
  parent : Nat
  argument : Nat
  cell : Nat := 0
  deriving Repr

def Layout.window (l : Layout) (counter : Nat) (facts : Facts) (args : List Nat) : List CallWindow → Prop
  | [w] => w.position = l.cell ∧ args[w.position]? = some l.parent ∧ w.position ≠ l.argument ∧ w.stride = 1 ∧
    role counter facts w.start = some .logical ∧ role counter facts w.count = some .width ∧
    (args[l.argument]?).bind (fun i => role counter facts (.reg i)) = some .logical
  | _ => False

instance : Decidable (Layout.window l c facts args ws) := by unfold Layout.window; split <;> infer_instance

def Layout.condition (l : Layout) (counter : Nat) (facts : Facts) (target : String) : Op → Prop
  | .call name _ args ws => name = target → l.window counter facts args ws
  | _ => True

instance : Decidable (Layout.condition l c facts target op) := by unfold Layout.condition; split <;> infer_instance

def rule (p : Order.Program) (l : Layout) (r : Iteration.Range) (target : String) (pc : Nat) (facts : Facts) (op : Op) : Prop :=
  retains p.graph l.parent op ∧ l.condition r.index facts target op ∧
    (pc = r.seed → r.first = .lit 0 ∧ r.inclusive = false ∧ role r.index facts (.reg r.limit) = some .requested)

instance : Decidable (rule p l c name pc facts op) := by unfold rule; infer_instance

variable (p : Order.Program) (l : Layout) (n : Nat) (c : Iteration.Range) (name : String)

def edges (at_ : Nat × Facts) : Result (List (Nat × Facts)) := do
  let (pc,facts) := at_
  match p.read pc with
  | some (.jump dest) => return [(dest,facts)]
  | some (.step op yes no) =>
    if !decide (rule p l c name pc facts op) then throw s!"PC {pc}: parent or callback coordinates differ"
    let out := next p.script c.index n facts op
    return if Alignment.refusal p.graph p.graph op then [(yes,out),(no,out)] else [(yes,out)]
  | _ => return []

abbrev reached (pc : Nat) (facts : Facts) :=
  Reach [(0,origin l.base l.count)] (edges p l n c name) (pc,facts)

structure Valid : Prop where
  parentBound : l.parent < n
  frame : privateSlot p.script l.parent
  base : privateSlot p.script l.base
  count : privateSlot p.script l.count
  counter : privateSlot p.script c.index
  condition : ∀ pc facts op y z, reached p l n c name pc facts → p.read pc = some (.step op y z) →
    rule p l c name pc facts op

def verify : Result (PLift (Valid p l n c name)) := do
  if bounds : l.parent < n ∧ privateSlot p.script l.parent ∧ privateSlot p.script l.base ∧
      privateSlot p.script l.count ∧ privateSlot p.script c.index then
    let transitions ← certifyFromRoots [(0,origin l.base l.count)] (edges p l n c name)
    return ⟨⟨bounds.1,bounds.2.1,bounds.2.2.1,bounds.2.2.2.1,bounds.2.2.2.2,by
      intro pc facts op y z path code
      obtain ⟨_,done⟩ := transitions.down path
      by_cases h : rule p l c name pc facts op
      · exact h
      · simp [edges,h,code,throw,bind,Except.bind] at done⟩⟩
  else throw "callback parent, inputs or range counter overlaps a local transfer"

variable {p l n c name}

private theorem jump (seen : reached p l n c name pc facts) (site : p.read pc = some (.jump dst)) :
    reached p l n c name dst facts := by
  have ok : edges p l n c name (pc,facts) = .ok [(dst,facts)] := by simp [edges,site,pure,Except.pure]
  exact .step seen ok (List.mem_cons_self ..)

private theorem edge (seen : reached p l n c name pc facts) (site : p.read pc = some (.step op y z))
    (condition : rule p l c name pc facts op) (ran : Performs p.graph d policy s op sample ok t) :
    reached p l n c name (if ok then y else z) (next p.script c.index n facts op) := by
  let out := next p.script c.index n facts op
  have found : edges p l n c name (pc,facts) =
      .ok (if Alignment.refusal p.graph p.graph op then [(y,out),(z,out)] else [(y,out)]) := by
    simp [out,edges,site,condition,pure,Except.pure,bind,Except.bind]
  apply Analysis.Reachable.Reach.step seen found
  cases ok
  · simp [ran.enabled rfl,out]
  · split <;> simp [out]

structure Inputs (l : Layout) (initial : Slots) (req : Request) : Prop where
  first : readArg initial (.reg l.base) = .ok req.first
  count : readArg initial (.reg l.count) = .ok req.count

theorem Valid.before (checked : Valid p l initial.size c name) (input : Inputs l initial req)
    (path : Order.Authored p d policy initial pc s events) :
    s.size = initial.size ∧ s[l.parent]? = initial[l.parent]? ∧
      ∃ facts, reached p l initial.size c name pc facts ∧ Holds p.script c.index req s facts := by
  induction path with
  | start =>
    exact ⟨rfl,rfl,origin l.base l.count,.root (by simp),Holds.origin checked.base checked.count input.first input.count⟩
  | jump _ site ih =>
    obtain ⟨width,parent,facts,active,holds⟩ := ih
    exact ⟨width,parent,facts,jump active site,holds⟩
  | act _ site ran ih =>
    obtain ⟨width,parent,facts,active,holds⟩ := ih
    have ok := checked.condition _ _ _ _ _ active site
    have orig := retained ok.1 ran (width.symm ▸ checked.parentBound)
    exact ⟨(size ran).trans width,orig.trans parent,_,edge active site ok ran,holds.step ran width⟩
  | localTransfer _ local_ ran ih =>
    obtain ⟨width,parent,facts,active,holds⟩ := ih
    have orig := stable ran (privateSlot.stable checked.frame local_)
    exact ⟨(size ran).trans width,orig.trans parent,facts,active,holds.transfer ran checked.counter local_⟩

/-- Each activation of this loop starts at zero and uses the count
    from the caller's argument, through any intervening value copies. -/
theorem Valid.bounds (checked : Valid p l initial.size c name) (picked : c.delivery = .call name)
    (input : Inputs l initial req) (trace : Records c p d policy initial pc s events marks)
    (hit : .begin lo hi ∈ marks) : lo = 0 ∧ hi = req.count.toNat := by
  induction trace with
  | begin => contradiction
  | jump _ _ ih | transfer _ _ _ ih => exact ih hit
  | action prior site _ ih =>
    rcases List.mem_append.mp hit with earlier | here
    · exact ih earlier
    obtain ⟨a,b,seed,first,read,rfl,rfl⟩ := c.opened picked here
    obtain ⟨_,_,facts,seen,held⟩ := checked.before input (records_iff.mp ⟨_,prior⟩)
    obtain ⟨zero,exclusive,count⟩ := (checked.condition _ facts _ _ _ seen site).2.2 seed
    rw [zero] at first
    cases first
    rw [held.value count read,exclusive]
    exact ⟨rfl,rfl⟩

/-- The loop and all calls to its selected target share the same
    counter. The parent and logical base refer to the initial caller. -/
structure Certificate (p : Order.Program) (n site : Nat) (target : String) (layout : Layout) where
  calls : CallRange p n site target
  positions : Valid p layout n (calls.range.watching target) target
  worker : CheckedProc
  found : p.graph.findProc? target = some worker
  local_ : worker.decl.nativeLeaf = none
  source : (p.script.frame.args[layout.parent]?).map (·.ty) = some .mutbytes
  visitor : (worker.decl.args[layout.cell]?).map (·.ty) = some .mutbytes

def certify (p : Order.Program) (n site : Nat) (target : String) (l : Layout) :
    Result (Certificate p n site target l) := do
  let calls ← certifyCalls p n site target
  let coords ← verify p l n (calls.range.watching target) target
  match found : p.graph.findProc? target with
  | none => throw "missing selected visitor"
  | some q =>
    match local_ : q.decl.nativeLeaf with
    | none =>
      if grant : (p.script.frame.args[l.parent]?).map (·.ty) = some .mutbytes ∧
          (q.decl.args[l.cell]?).map (·.ty) = some .mutbytes then
        return ⟨calls,coords.down,q,found,local_,grant.1,grant.2⟩
      else throw "expected a writable parent and callback cell"
    | some _ => throw "requires a local visitor body"

end Vive.Compiler.Correspondence.Iteration.Cells
