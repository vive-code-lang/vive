-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Framed.Grants.Image

/-! When a call lends disjoint byte ranges, its grant worker returns
    each prepared range intact. Check the read of the descriptor length,
    its reborrow and the result at every successful return. -/
namespace Vive.Compiler.Correspondence.Framed.Grants.Siblings
open Core Reference
open Frame.Order (Performs Actual Event)

private theorem length (step : Performs g d policy s (.len n src) sample ok t)
    (held : liveAt s src = .ok (.byteView view)) (room : n < s.size) :
    readArg t (.reg n) = .ok view.length.toUInt64 := by
  cases step with
  | primitive ran =>
    simp only [runOp,readLength,held,bind,Except.bind,pure,Except.pure,Except.ok.injEq] at ran
    cases ran
    simp only [readArg,liveAt_set_self room,bind,Except.bind,pure,Except.pure]
  | denied no => contradiction
  | scheduled no => cases no

def opening (layout : Option ObjectShape.Layout) (first count : Arg) :=
  layout.elim (.bytes first count) fun row => Method.view first count ⟨⟨row,.same⟩,rfl⟩

@[simp] private theorem opening_coordinates (layout : Option ObjectShape.Layout) :
    (opening layout first count).coordinates = [first,count] := by cases layout <;> rfl

private theorem whole (step : Performs g d policy s ((opening layout (.lit 0) (.reg n)).operation dst src) sample true t)
    (held : liveAt s src = .ok (.byteView view)) (room : dst < s.size)
    (size : readArg s (.reg n) = .ok view.length.toUInt64) (fit : view.length.toUInt64.toNat = view.length) :
    liveAt t dst = .ok (.byteView view) := by
  obtain ⟨_,_,ran,ok,_,rfl⟩ := Method.executed step
  obtain ⟨_,_,raw,image,slots⟩ := Method.image ran ok
  cases Except.ok.inj (held.symm.trans raw)
  cases layout
  · cases image with
    | bytes same start count projected =>
      cases same
      cases start
      cases Except.ok.inj (size.symm.trans count)
      simp [ByteView.window,fit] at projected
      subst_vars
      rw [slots]
      exact liveAt_set_self room _
  · cases image with
    | view same start count _ =>
      cases same
      cases start
      cases Except.ok.inj (size.symm.trans count)
      simp [fit] at slots
      rw [slots]
      exact liveAt_set_self room _

private def reborrow (layout : Option ObjectShape.Layout) (src dst n : Nat) : Consumer (Bool × Bool) :=
  ⟨dst, (false,false),fun op ok (measured,ready) =>
    (decide (op = .len n src) || (measured && Frame.Homes.stable op n),
     (measured && ok && decide (op = (opening layout (.lit 0) (.reg n)).operation dst src)) || (ready && Frame.Homes.stable op dst)),
    Prod.snd⟩

private def steady (src : Nat) : Instr → Bool
  | .step op .. => Frame.Homes.stable op src
  | _ => true

private theorem reborrowed {q : CheckedProc} (keep : q.code.all (steady src))
    (run : Actual g q policy initial pc s log) (bound : n < initial.size ∧ dst < initial.size)
    (start : liveAt initial src = .ok (.byteView v)) (fit : v.length.toUInt64.toNat = v.length) :
    liveAt s src = .ok (.byteView v) ∧ ∃ state, (reborrow layout src dst n).Seen g q pc state ∧
      (state.1 = true → readArg s (.reg n) = .ok v.length.toUInt64) ∧
      (state.2 = true → liveAt s dst = .ok (.byteView v)) := by
  induction run with
  | start => exact ⟨start,_,.initial,by simp [reborrow],by simp [reborrow]⟩
  | jump _ at_ ih =>
    obtain ⟨held,m,seen,read_,given⟩ := ih
    exact ⟨held,m,seen.jump at_,read_,given⟩
  | localTransfer _ no => contradiction
  | @act i before events op y z sample ok t past at_ took ih =>
    obtain ⟨held,⟨measured,ready⟩,seen,read_,given⟩ := ih
    obtain ⟨inside,eq⟩ := Array.getElem?_eq_some_iff.mp at_
    have same := Array.all_eq_true.mp keep _ inside
    rw [eq] at same
    refine ⟨(Frame.Lifetime.unchanged (key:=.reg src) took same).trans held,_,seen.act at_ took,?_,?_⟩
    · simp only [reborrow,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq]
      rintro (rfl | ⟨read,kept⟩)
      · exact length took held (past.size.symm ▸ bound.1)
      · exact (sameArg (Frame.Lifetime.unchanged (key:=.reg n) took kept)).trans (read_ read)
    · simp only [reborrow,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq]
      rintro (⟨⟨read,rfl⟩,rfl⟩ | ⟨sent,kept⟩)
      · exact whole took held (past.size.symm ▸ bound.2) (read_ read) fit
      · exact (Frame.Lifetime.unchanged (key:=.reg dst) took kept).trans (given sent)

structure Call where
  parent : Nat
  dst : Nat
  name : String
  types : List Ty
  args : List Nat
  windows : List CallWindow
  part : CallWindow
  layout : Option ObjectShape.Layout
  last : CallWindow
  out : Nat

namespace Call
variable {b : Call}

def op (b : Call) : Op := .call b.name b.types b.args b.windows
def method (b : Call) := opening b.layout b.part.start b.part.count
def route (b : Call) : Route := ⟨⟨b.parent,{},b.parent⟩,b.dst,b.method⟩

abbrev Positions (b : Call) :=
  (b.part.stride = b.layout.elim 1 (·.size) ∧ (b.windows.map (·.position)).Nodup) ∧ (∀ w ∈ b.windows, w.position < b.args.length ∧ w.position ≠ b.out) ∧
  b.part ∈ b.windows ∧ b.args[b.part.position]? = some b.parent ∧
  b.last ∈ b.windows ∧ Analysis.ListCounts.Last b.args b.parent b.last.position ∧ Analysis.ListCounts.Last b.args b.dst b.out

private def returning (q : CheckedProc) (i : Nat) := q.code[i]? matches some (.ret true)

abbrev Worker (b : Call) (g : Checked) (q : CheckedProc) :=
  q.decl.nativeLeaf = none ∧ b.args.length = q.decl.args.length ∧
  b.args.length < q.decl.slots.length ∧ q.code.all (steady b.part.position) ∧
  ∀ pc m, (reborrow b.layout b.part.position b.out b.args.length).Seen g q pc m → returning q pc → m.2 = true

private theorem copied {args : Slots} (checked : b.Worker g q) (positions : b.Positions)
    (ready : prepareCall s b.args b.windows = .ok (some (args,parents)))
    (history : Provider.History g policy supply q (entrySlots q args) pc back)
    (ret : q.code[pc]? = some (.ret true)) :
    ∃ v child, s[b.parent]! = some (.byteView v) ∧
      (restoreParents parents back)[b.out]! = some (.byteView child) ∧ WindowSlice s b.part v child := by
  obtain ⟨_,arity,scratch,unchanged,passes⟩ := checked
  obtain ⟨⟨_,single⟩,range_,use_,base,_,_,dst⟩ := positions
  have fits := fun w h => (range_ w h).1
  have n := prepare_size ready
  have size := entrySlots_width (q:=q) (n.trans arity)
  obtain ⟨_,trace⟩ := Frame.Order.traced history
  rcases prepare_exact b.windows (preparedInputs ready fits) single with no|⟨_,_,prep,all⟩
  · rw [ready] at no; cases no
  cases Option.some.inj (Except.ok.inj (prep.symm.trans ready))
  obtain ⟨v,child,source,target,cut⟩ := all b.part use_
  have bounded : child.length.toUInt64.toNat = child.length := by
    obtain ⟨_,_,_,_,h⟩ := cut
    unfold ByteView.window at h
    split at h <;> try contradiction
    cases Option.some.inj h
    simp
  have input : liveAt (entrySlots q args) b.part.position = .ok (.byteView child) := by
    rw [liveAt_iff,entrySlots_value (n.symm ▸ fits _ use_)]
    exact target
  have space : b.out < (entrySlots q args).size := by
    rw [size]; exact Nat.lt_trans (List.getElem?_eq_some_iff.mp dst.1).1 scratch
  obtain ⟨_,m,seen,_,take_⟩ := reborrowed (layout := b.layout) unchanged trace ⟨size.symm ▸ scratch,space⟩ input bounded
  refine ⟨v,child,by simpa [base] using source,?_,cut⟩
  rw [restore_plain_value ready (fun w h => (range_ w h).2)]
  exact liveAt_iff.mp (take_ (passes pc m seen (by simp [returning,ret])))

/-- The caller sees a successful projection and the same child in
    the returned frame. Keep its coordinates until their use. -/
def Receipt (b : Call) (s : Slots) (log : List Event) (v child : ByteView) :=
  ∃ before returned, Event.returned (Frame.Order.invocation before b.name b.types b.args b.windows) true returned ∈ log ∧
    b.Positions ∧ before[b.parent]! = some (.byteView v) ∧ returned[b.out]! = some (.byteView child) ∧
    WindowSlice before b.part v child ∧ b.route.Available s before

theorem Receipt.current (h : b.Receipt s log v child) :
    liveAt s b.parent = .ok (.byteView v) ∧ WindowSlice s b.part v child := by
  obtain ⟨_,_,_,_,source,_,⟨a,n,start,count,cut⟩,held⟩ := h
  exact ⟨(held (.reg b.parent) (by simp [Route.keys,route])).trans (liveAt_iff.mpr source),
    a,n,(sameArg (held _ (by simp [Route.keys,route,method]))).trans start,
    (sameArg (held _ (by simp [Route.keys,route,method]))).trans count,cut⟩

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

structure Valid (b : Call) (g : Checked) (q : CheckedProc) (actuals : List Nat) : Prop where
  source : b.parent < q.decl.slots.length
  slot : b.dst < q.decl.slots.length
  roles : b.Positions
  stable : b.method.coordinates.all (Frame.Lifetime.stable b.op)
  helper : ∃ w, g.findProc? b.name = some w ∧ b.Worker g w
  consumed : ∀ pc state, b.flow.Seen g q pc state → consumes q actuals pc → state = true

private theorem accept (h : b.Valid g q actuals) (width : s.size = q.decl.slots.length)
    (took : Performs g q.decl policy s b.op sample true t) : b.issued t (log ++ [sample]) := by
  obtain ⟨src,dst,positions,coords,⟨q',target,worker⟩,_⟩ := h
  have ⟨final,last,output⟩ := positions.2.2.2.2
  have keep := fun a mem => Frame.Lifetime.unchanged took (List.all_eq_true.mp coords a mem)
  unfold op at took
  have restored := took.parent target worker.1 final last.1 last.2 (width.symm ▸ src)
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
    obtain ⟨v,child,raw,arrived,cut⟩ := copied worker positions prep history ret
    refine ⟨v,child,⟨_,_,by simp,positions,raw,arrived,cut,?_⟩,?_⟩
    · intro key member
      rcases List.mem_cons.mp member with rfl|other
      · simp only [Frame.Lifetime.content,route,liveAt,restored]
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
    · exact accept h (past.size.trans width) took
    · obtain ⟨v,child,⟨before,back,noted,pos,parent,received,cut,held⟩,last⟩ := hold on_
      exact ⟨v,child,⟨before,back,List.mem_append_left _ noted,pos,parent,received,cut,
        fun a ha => (Route.Available.holds took keep a ha).trans (held a ha)⟩,
        (Frame.Lifetime.unchanged (key:=.reg b.dst) took stable).trans last⟩

theorem Valid.delivered (h : b.Valid g q actuals) (width : initial.size = q.decl.slots.length)
    (run : Actual g q policy initial pc s log)
    (call : q.code[pc]? = some (.step (.call target ts actuals ws) y no)) :
    ∃ v child, b.Receipt s log v child ∧ liveAt s b.dst = .ok (.byteView child) := by
  obtain ⟨_,seen,got⟩ := reached h width run
  exact got (h.consumed _ _ seen (by simp [consumes,call]))

def check (b : Call) (g : Checked) (q : CheckedProc) (actuals : List Nat) : Option (PLift (b.Valid g q actuals)) := do
  match target : g.findProc? b.name with
  | none => none
  | some w =>
    if outer : b.parent < q.decl.slots.length ∧ b.dst < q.decl.slots.length ∧ b.Positions ∧
        b.method.coordinates.all (Frame.Lifetime.stable b.op) then
      if inner : w.decl.nativeLeaf = none ∧ b.args.length = w.decl.args.length ∧
          b.args.length < w.decl.slots.length ∧ w.code.all (steady b.part.position) then
        let passed ← ((reborrow b.layout b.part.position b.out b.args.length).checkAt g w (returning w) "missing child").toOption
        let kept ← (b.flow.checkAt g q (consumes q actuals) "missing view grant").toOption
        return ⟨outer.1,outer.2.1,outer.2.2.1,outer.2.2.2,
          ⟨w,target,inner.1,inner.2.1,inner.2.2.1,inner.2.2.2,passed.down⟩,kept.down⟩
    none

def candidate? (g : Checked) (q : CheckedProc) (dst : Nat) : Instr → Option Call
  | .step (.call name ts ids ws) .. => do
    guard (!ws.isEmpty)
    let out ← ids.idxOf? dst
    let part ← ws.find? (fun w => w.position + ids.length / 2 == out)
    let src ← ids[part.position]?
    let last ← ws.find? fun w => decide (Analysis.ListCounts.Last ids src w.position)
    let layout ← match q.decl.slots[src]!.ty with
      | .view _ elem => (ObjectShape.layoutOf g.records elem).toOption.map some
      | _ => some none
    return ⟨src,dst,name,ts,ids,ws,part,layout,last,out⟩
  | _ => none

end Call
end Vive.Compiler.Correspondence.Framed.Grants.Siblings
