-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Framed.Grants.Image
import Vive.Core.Optimize.LoanSplitProof
import Vive.Core.WordInputs
import Vive.Core.Reference.WindowSeparation

/-! When a call lends disjoint byte ranges, its grant worker returns
    each prepared descriptor intact. Check the direct reborrow and
    its publication on every successful exit. -/
namespace Vive.Compiler.Correspondence.Framed.Grants.Siblings
open Core Reference
open Frame.Order (Performs Actual Event)

def opening (layout : Option ObjectShape.Layout) (first count : Arg) :=
  layout.elim (.bytes first count) fun row => Method.view first count ⟨⟨row,.same⟩,rfl⟩

@[simp] private theorem opening_coordinates (layout : Option ObjectShape.Layout) :
    (opening layout first count).coordinates = [first,count] := by cases layout <;> rfl

structure Call where
  /-- The descriptor for the written parent, before any prefix grants. -/
  parent : Nat
  dst : Nat
  name : String
  types : List Ty
  args : List Nat
  windows : List CallWindow
  input : Nat
  layout : Option ObjectShape.Layout
  last : Nat
  out : Nat
  /-- The input slot of this particular grant. -/
  holder : Nat

namespace Call
variable {b : Call}

def op (b : Call) : Op := .call b.name b.types b.args b.windows
def part? (b : Call) := b.windows.find? (·.position == b.input)
def method? (b : Call) := b.part?.map fun w => opening b.layout w.start w.count
/-- Without a cut, the route keeps just the parent descriptor in scope. -/
def route (b : Call) : Route := ⟨⟨b.parent,{},b.parent⟩,b.dst,b.method?.getD .shared⟩

abbrev Positions (b : Call) :=
  (b.windows.map (·.position)).Nodup ∧ (∀ w ∈ b.windows, w.position < b.args.length ∧ w.position ≠ b.out) ∧
  b.part?.all (·.stride == b.layout.elim 1 (·.size)) ∧ b.args[b.input]? = some b.holder ∧
  (∃ w ∈ b.windows, b.args[w.position]? = some b.holder) ∧
  Analysis.ListCounts.Last b.args b.holder b.last ∧ Analysis.ListCounts.Last b.args b.dst b.out

abbrev Worker (b : Call) (q : CheckedProc) :=
  q.decl.nativeLeaf = none ∧ b.args.length = q.decl.args.length ∧ LoanSplit.forwards b.input b.out q ∧
  q.code.all (ScalarInputs.keeps b.last)

private theorem copied {args : Slots} (checked : b.Worker q) (positions : b.Positions)
    (ready : prepareCall s b.args b.windows = .ok (some (args,parents)))
    (history : Provider.History g policy supply q (entrySlots q args) pc back)
    (ret : q.code[pc]? = some (.ret true)) :
    ∃ v child, s[b.holder]! = some (.byteView v) ∧
      (restoreParents parents back)[b.out]! = some (.byteView child) ∧ Portion s v child b.part? := by
  obtain ⟨_,arity,passes,_⟩ := checked
  obtain ⟨single,range_,_,base,⟨anchor,here,host⟩,_,dst⟩ := positions
  have fits := fun w h => (range_ w h).1
  have n := prepare_size ready
  have size := entrySlots_width (q:=q) (n.trans arity)
  rcases prepare_exact b.windows (preparedInputs ready fits) single with no|⟨_,_,prep,all⟩
  · rw [ready] at no; cases no
  cases Option.some.inj (Except.ok.inj (prep.symm.trans ready))
  have space : b.out < (entrySlots q args).size := by
    have output := (List.getElem?_eq_some_iff.mp dst.1).1
    simpa [size,Proc.slots,←arity] using Nat.lt_add_right q.decl.locals.length output
  rw [restore_plain_value ready (fun w h => (range_ w h).2),LoanSplit.forwarded passes space history ret,
    entrySlots_value (n.symm ▸ (List.getElem?_eq_some_iff.mp base).1)]
  cases part : b.part? with
  | some w =>
    have pos := List.find?_some part
    have index : w.position = b.input := by simpa using pos
    obtain ⟨v,child,source,target,cut⟩ := all w (List.mem_of_find?_eq_some part)
    exact ⟨v,child,by simpa [index,base] using source,by rw [←index,target]; rfl,cut⟩
  | none =>
    obtain ⟨v,_,source,_⟩ := all anchor here
    have plain : ∀ w ∈ b.windows, w.position ≠ b.input := by simpa [part?] using part
    rw [prepare_value ready plain base]
    have held : s[b.holder]! = some (.byteView v) := by simpa [host] using source
    exact ⟨v,v,held,by rw [held]; rfl,rfl⟩

/-- The caller sees a successful projection and the same child in
    the returned frame. Keep its coordinates until their use. -/
def Receipt (b : Call) (s : Slots) (log : List Event) (v child : ByteView) :=
  ∃ before returned, Event.returned (Frame.Order.invocation before b.name b.types b.args b.windows) true returned ∈ log ∧
    b.Positions ∧ before[b.parent]! = some (.byteView v) ∧ returned[b.out]! = some (.byteView child) ∧
    (∃ u, before[b.holder]! = some (.byteView u) ∧ u.PrefixOf v ∧ Portion before u child b.part?) ∧
    Portion before v child b.part? ∧ b.route.Available s before

theorem Receipt.current (h : b.Receipt s log v child) :
    liveAt s b.parent = .ok (.byteView v) ∧ Portion s v child b.part? := by
  obtain ⟨_,_,_,_,source,_,_,part,held⟩ := h
  refine ⟨(held (.reg b.parent) (by simp [Route.keys,route])).trans (liveAt_iff.mpr source),?_⟩
  cases selected : b.part? <;> rw [selected] at part
  · exact part
  obtain ⟨a,n,start,count,cut⟩ := part
  exact ⟨a,n,(sameArg (held _ (by simp [Route.keys,route,method?,selected]))).trans start,
    (sameArg (held _ (by simp [Route.keys,route,method?,selected]))).trans count,cut⟩

private def issued (b : Call) (s : Slots) (log : List Event) :=
  ∃ v child, b.Receipt s log v child ∧ liveAt s b.dst = .ok (.byteView child)

private def flow (b : Call) : Consumer Bool :=
  ⟨b.dst,false,fun op ok prior =>
    (ok && decide (op = b.op)) || (prior && b.route.fixed op && Frame.Homes.stable op b.dst),id⟩

-- The issuing call uses the same slot as a vacant destination.
-- Require the loan on entry to the consuming frame.
private def consumes (q : CheckedProc) (actuals : List Nat) (pc : Nat) :=
  match (q.code[pc]? : Option Instr) with
  | some (.step (Operation.call _ _ ids _) ..) => ids == actuals
  | _ => false

/-- At the issuing call, recover the selected range on the lexical
    parent and keep that parent through the return. -/
def Rooted (b : Call) (g : Checked) (q : CheckedProc) : Prop :=
  ∀ {policy initial pc s log y n u child}, initial.size = q.decl.slots.length →
    Actual g q policy initial pc s log → q.code[pc]? = some (.step b.op y n) →
    s[b.holder]! = some (.byteView u) → Portion s u child b.part? →
    ∃ v, s[b.parent]! = some (.byteView v) ∧ u.PrefixOf v ∧ Portion s v child b.part? ∧
      (b.parent = b.holder ∨ Frame.Homes.stable b.op b.parent)

private theorem direct (same : b.parent = b.holder) : b.Rooted g q := by
  intro _ _ _ _ _ _ _ u _ _ _ _ source cut
  exact ⟨u,by rwa [same],⟨rfl,Nat.le_refl _⟩,cut,.inl same⟩

structure Valid (b : Call) (g : Checked) (q : CheckedProc) (actuals : List Nat) : Prop where
  source : b.holder < q.decl.slots.length
  slot : b.dst < q.decl.slots.length
  roles : b.Positions
  stable : b.route.method.coordinates.all (Frame.Lifetime.stable b.op)
  helper : ∃ w, g.findProc? b.name = some w ∧ b.Worker w
  root : b.Rooted g q
  consumed : ∀ pc state, b.flow.Seen g q pc state → consumes q actuals pc → state = true

private theorem accept (h : b.Valid g q actuals) (initialWidth : initial.size = q.decl.slots.length)
    (past : Actual g q policy initial pc s log) (here : q.code[pc]? = some (.step b.op y n))
    (took : Performs g q.decl policy s b.op sample true t) : b.issued t (log ++ [sample]) := by
  have width := past.size.trans initialWidth
  have origin := @h.root policy initial pc s log y n
  have unchanged := fun stable => Frame.Lifetime.unchanged (key:=.reg b.parent) took stable
  obtain ⟨src,dst,positions,coords,⟨q',target,worker⟩,_,_⟩ := h
  have ⟨_,last,output⟩ := positions.2.2.2.2
  have keep := fun a mem => Frame.Lifetime.unchanged took (List.all_eq_true.mp coords a mem)
  unfold op at took
  generalize ws : b.windows = wins at took
  generalize tag : true = ok at took
  cases took with
  | denied | declined => contradiction
  | scheduled no => cases no
  | primitive no => contradiction
  | returned reply =>
    cases tag
    subst wins
    obtain ⟨_,_,_,_,_,prep,history,ret,rfl⟩ := reply.worker target worker.1
    have preserved := WordInputs.reference_kept worker.2.2.2 history.toRaw
    have restored := restored_slot last.1 last.2 (width.symm ▸ src) (restore_formal prep last.1 preserved)
    obtain ⟨v,child,raw,arrived,cut⟩ := copied worker positions prep history ret
    obtain ⟨parent,rooted,pref,proj,hold⟩ := origin initialWidth past here raw cut
    refine ⟨parent,child,⟨_,_,by simp,positions,rooted,arrived,⟨v,raw,pref,cut⟩,proj,?_⟩,?_⟩
    · intro key member
      rcases List.mem_cons.mp member with rfl|other
      · rcases hold with same|stable
        · simp only [Frame.Lifetime.content,route,liveAt,same,restored]
        · exact unchanged stable
      · exact keep _ other
    · rw [liveAt_iff,CallInventory.value_eq_join,Range.restore_moved,Range.restore_at output (width.symm ▸ dst),arrived]
      rfl

private theorem reached (h : b.Valid g q actuals) (width : initial.size = q.decl.slots.length)
    (run : Actual g q policy initial pc s log) :
    ∃ state, b.flow.Seen g q pc state ∧ (state = true → b.issued s log) := by
  induction run with
  | start => exact ⟨_,.initial,by simp [flow]⟩
  | jump _ here ih => obtain ⟨_,seen,hold⟩ := ih; exact ⟨_,seen.jump here,hold⟩
  | localTransfer _ no => contradiction
  | @act _ _ _ _ _ _ _ ok _ past here took ih =>
    obtain ⟨_,seen,hold⟩ := ih
    refine ⟨_,seen.act here took,?_⟩
    simp only [flow,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq]
    rintro (⟨rfl,rfl⟩ | ⟨⟨on_,keep⟩,stable⟩)
    · exact accept h width past here took
    · obtain ⟨v,child,⟨before,back,noted,pos,parent,received,pref,cut,held⟩,last⟩ := hold on_
      exact ⟨v,child,⟨before,back,List.mem_append_left _ noted,pos,parent,received,pref,cut,
        fun a ha => (Route.Available.holds took keep a ha).trans (held a ha)⟩,
        (Frame.Lifetime.unchanged (key:=.reg b.dst) took stable).trans last⟩

theorem Valid.delivered (h : b.Valid g q actuals) (width : initial.size = q.decl.slots.length)
    (run : Actual g q policy initial pc s log)
    (call : q.code[pc]? = some (.step (.call target ts actuals ws) y no)) :
    ∃ v child, b.Receipt s log v child ∧ liveAt s b.dst = .ok (.byteView child) := by
  obtain ⟨_,seen,got⟩ := reached h width run
  exact got (h.consumed _ _ seen (by simp [consumes,call]))

private def issued? (b : Call) (g : Checked) (q : CheckedProc) (actuals : List Nat) (origin : b.Rooted g q) : Option (PLift (b.Valid g q actuals)) := do
  match target : g.findProc? b.name with
  | none => none
  | some w =>
    if outer : b.holder < q.decl.slots.length ∧ b.dst < q.decl.slots.length ∧ b.Positions ∧
        b.route.method.coordinates.all (Frame.Lifetime.stable b.op) then
      if worker : b.Worker w then
        let kept ← (b.flow.checkAt g q (consumes q actuals) "missing view grant").toOption
        return ⟨outer.1,outer.2.1,outer.2.2.1,outer.2.2.2,⟨w,target,worker⟩,origin,kept.down⟩
    none

def candidate? (g : Checked) (q : CheckedProc) (dst : Nat) : Instr → Option Call
  | .step (.call name ts ids ws) .. => do
    guard (!ws.isEmpty)
    let out ← ids.idxOf? dst
    let count := ids.length / 2
    guard (out ≥ count)
    let input := out - count
    let src ← ids[input]?
    let layout ← match q.decl.slots[src]!.ty, q.decl.slots[dst]!.ty with
      | .view _ elem, .view .. => (ObjectShape.layoutOf g.records elem).toOption.map some
      | _, _ => some none
    return ⟨src,dst,name,ts,ids,ws,input,layout,count-1,out,src⟩
  | _ => none

private abbrev Link (pre b : Call) :=
  pre.parent = b.parent ∧ pre.dst = b.holder ∧
  pre.part?.any (·.start == .lit 0) ∧ b.part?.isSome ∧ Frame.Homes.stable b.op b.parent

private theorem Rooted.extend (prior : pre.Valid g q b.args) (from_ : Link pre b) : b.Rooted g q := by
  intro policy initial pc s log y n u child width past here source cut
  obtain ⟨same,dst,zero,part,stable⟩ := from_
  obtain ⟨v,middle,receipt,held⟩ := prior.delivered width past here
  rw [dst,liveAt_iff,source] at held
  cases held
  obtain ⟨found,earlier⟩ := receipt.current
  rw [same,liveAt_iff] at found
  cases pref : pre.part? <;> simp [pref] at zero
  rw [pref] at earlier
  cases method : b.part? <;> simp [method] at part
  rw [method] at cut
  have held := WindowSlice.prefix earlier zero
  exact ⟨v,found,held,WindowSlice.enlarge cut held,.inr stable⟩

/-- Only an earlier successful grant returning the exact prefix can justify the next one. -/
private def prefix? (g : Checked) (q : CheckedProc) (b : Call) : List Instr → Option (PLift (b.Rooted g q))
  | [] => none
  | ins :: prior =>
    let link? := do
      let worker ← candidate? g q b.holder ins
      let pre := {worker with parent := b.parent}
      if link : Link pre b then
        let source ← if root : pre.parent = pre.holder then some ⟨direct root⟩ else prefix? g q pre prior
        let seen ← pre.issued? g q b.args source.down
        return ⟨Rooted.extend seen.down link⟩
      else none
    link? <|> prefix? g q b prior

def check (b : Call) (g : Checked) (q : CheckedProc) (actuals : List Nat) : Option (PLift (b.Valid g q actuals)) := do
  let source ← if root : b.parent = b.holder then some ⟨direct root⟩ else prefix? g q b q.code.toList.reverse
  b.issued? g q actuals source.down

end Call
end Vive.Compiler.Correspondence.Framed.Grants.Siblings
