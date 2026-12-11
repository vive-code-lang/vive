-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Framed.Arguments
import Vive.Compiler.Correspondence.Framed.FieldRoutes

/-! During an explicit loan, every explicitly edited or moved path
    of a recorded logical call is disjoint, including in the call
    that receives the reference. The same prefix relation holds in
    the source and the instantiated record layout. -/
namespace Vive.Compiler.Correspondence.Framed
open Core
namespace LoanOrder

abbrev Path := String × List String

def pc (s : Frame.Script) (call : InvocationPlan) := ((call.call s).toOption.map Invocation.pc).getD 0

structure Window where
  path : Path
  start : Nat
  stop : Nat

def loan (s : Frame.Script) (last : Nat) (arg : NamedInput) : Option Window := do
  let r ← arg.read?
  let some (.loan,ks) := r.access | none
  return ⟨(r.place,ks),InvocationPlan.position s r,last⟩

def outstanding (s : Frame.Script) (sites : List InvocationPlan) : List Window :=
  sites.flatMap fun site => site.arguments.inputs.filterMap (loan s (pc s site))

def exclusive (s : Frame.Script) (sites : List InvocationPlan) : List (Path × Nat) :=
  sites.flatMap fun site =>
    (site.arguments.expanded.filterMap (Address.direct s site.arguments.scope)).map (·,pc s site)

abbrev Diverge (a b : List α) := ¬a <+: b ∧ ¬b <+: a

abbrev Apart (s : Frame.Script) (a b : Path) :=
  (Address.ownerSlot s a.1).toOption ≠ (Address.ownerSlot s b.1).toOption ∨ Diverge a.2 b.2

abbrev Valid (s : Frame.Script) (sites : List InvocationPlan) :=
  ∀ w ∈ outstanding s sites, ∀ e ∈ exclusive s sites, w.start < e.2 → e.2 ≤ w.stop → Apart s w.path e.1

def check (s : Frame.Script) (sites : List InvocationPlan) : Result (PLift (Valid s sites)) :=
  if separated : Valid s sites then .ok ⟨separated⟩
  else .error "an edit or move overlaps an outstanding shared loan"

theorem Apart.written (proof : Apart s (base,fields) (root,keys)) :
    base ≠ root ∨ Diverge fields keys := by
  rcases proof with separate|fork
  · exact .inl (fun same => separate (by rw [same]))
  · exact .inr fork

theorem Apart.typed {p : Frame.Order.Program} (proof : Apart p.script (base,fields) (root,keys))
    (a : Address.ownerSlot p.script base = .ok (.reg first)) (b : Address.ownerSlot p.script root = .ok (.reg second))
    (r : FieldLoan.Route p (FieldLoan.typeOf p first) fields is_ t)
    (s : FieldLoan.Route p (FieldLoan.typeOf p second) keys js u) :
    first ≠ second ∨ Diverge is_ js := by
  by_cases eq : first = second
  · subst second
    rcases proof with different|apart
    · simp [a,b] at different
    · exact .inr ⟨fun h => apart.1 ((r.prefix s).mpr h),fun h => apart.2 ((s.prefix r).mpr h)⟩
  · exact .inl eq

theorem Valid.paths {site other : InvocationPlan}
    (proof : Valid s sites) (h : site ∈ sites) (outer : site.call s = .ok inv)
    (origin : site.SampleAt s k base (some (.loan,fields)) start)
    (nested : other ∈ sites) (here : other.call s = .ok inner)
    (live : start < inner.pc ∧ inner.pc ≤ inv.pc)
    (input_ : expr ∈ other.arguments.expanded) (write_ : Address.direct s other.arguments.scope expr = some (right,keys)) :
    Apart s (base,fields) (right,keys) := by
  obtain ⟨arg,r,at_,used,eq,mark⟩ := origin
  obtain ⟨owner,access⟩ := Prod.mk.inj eq
  have w : ⟨(base,fields),start,inv.pc⟩ ∈ outstanding s sites := by
    apply List.mem_flatMap.mpr
    refine ⟨site,h,List.mem_filterMap.mpr ⟨arg,List.mem_of_getElem? at_,?_⟩⟩
    simp [loan,pc,used,access,owner,InvocationPlan.position,outer,mark,Except.toOption]
  have e : ((right,keys),inner.pc) ∈ exclusive s sites := by
    apply List.mem_flatMap.mpr
    refine ⟨other,nested,List.mem_map.mpr ⟨_,List.mem_filterMap.mpr ⟨expr,input_,write_⟩,?_⟩⟩
    simp [pc,here,Except.toOption]
  exact proof _ w _ e live.1 live.2

end LoanOrder

/-- Every explicit loan has a lexical marker strictly before the
    instruction invoking its consumer. Its route contains one
    instantiated ordinal for each written field name. -/
theorem InvocationPlan.Valid.borrow {site : InvocationPlan} {k : Nat}
    (valid : site.Valid src p q) (call : site.call p.script = .ok inv)
    (input_ : site.arguments.expanded[k]? = some e)
    (shared : site.arguments.scope.loan? e = some (name,keys)) :
    ∃ begin_ owner actual path ty,
      site.SampleAt p.script k name (some (.loan,keys)) begin_ ∧ begin_ < inv.pc ∧
      Capture.operand p.script name = .ok (.reg owner) ∧ FieldLoan.locate p owner keys .loan = .ok (actual,path) ∧
      FieldLoan.Route p (FieldLoan.typeOf p owner) keys (FieldLoan.ordinals p owner keys path) ty := by
  obtain ⟨_,here,_,_,_,_,all⟩ := valid
  cases Except.ok.inj (here.symm.trans call)
  obtain ⟨x,_,hit,_⟩ := site.arguments.atOperand input_
  obtain ⟨r,read_,place,mode⟩ := Arguments.observed input_ hit (PlaceScope.reference shared)
  obtain ⟨_,_,_,ok⟩ := all _ (List.mem_of_getElem? hit)
  obtain ⟨c,m,got,proof,_⟩ := ok r read_
  obtain ⟨typed,first,_⟩ := Framed.Invocation.resolve_source got
  rw [place,mode] at typed
  obtain ⟨owner,actual,path,found,layout,_,rfl⟩ := Framed.Invocation.input.selected typed
  obtain ⟨ty,route⟩ := FieldLoan.Route.typed layout
  refine ⟨c.readAt,owner,actual,path,ty,⟨x,r,hit,read_,by simp [InputRead.origin,place,mode],first⟩,?_,found,layout,route⟩
  have early : c.readAt < c.commitAt := by
    rcases proof.1 with impossible|⟨v,_⟩
    · exact impossible.2.elim
    · exact v.1
  exact Nat.lt_of_lt_of_le early (Nat.le_trans proof.2.1.le proof.2.2.le)

/-- From a named loan in the expanded input list, obtain its
    interval and instantiated ordinals. Every recorded edit or
    move in that interval uses a different root or diverges at a
    field in both its source spelling and its typed route. -/
def InvocationPlan.Separated (p : Frame.Order.Program) (sites : List InvocationPlan) (site : InvocationPlan)
    (inv : Invocation) (k : Nat) (name : String) (keys : List String) :=
  ∃ first owner where_ path ty,
    site.SampleAt p.script k name (some (.loan,keys)) first ∧ first < inv.pc ∧
    Capture.operand p.script name = .ok (.reg owner) ∧ FieldLoan.locate p owner keys .loan = .ok (where_,path) ∧
    FieldLoan.Route p (FieldLoan.typeOf p owner) keys (FieldLoan.ordinals p owner keys path) ty ∧
    ∀ other ∈ sites, ∀ inner, other.call p.script = .ok inner → first < inner.pc → inner.pc ≤ inv.pc →
      ∀ (j : Nat) expr base fields, other.arguments.expanded[j]? = some expr →
        Address.direct p.script other.arguments.scope expr = some (base,fields) →
        ∃ root slot t, Address.Stored p (base,fields) root slot ∧
          FieldLoan.Route p (FieldLoan.typeOf p root) fields (FieldLoan.ordinals p root fields {}) t ∧
          (name ≠ base ∨ LoanOrder.Diverge keys fields) ∧
          (owner ≠ root ∨ LoanOrder.Diverge (FieldLoan.ordinals p owner keys path) (FieldLoan.ordinals p root fields {}))

theorem LoanOrder.Valid.separates {p : Frame.Order.Program} {k : Nat}
    (order : LoanOrder.Valid p.script sites) (all : ∀ x ∈ sites, x.Valid src p q)
    (mem : site ∈ sites) (hit : site.call p.script = .ok inv)
    (input_ : site.arguments.expanded[k]? = some e)
    (loan_ : site.arguments.scope.loan? e = some (name,keys)) :
    InvocationPlan.Separated p sites site inv k name keys := by
  obtain ⟨first,owner,sub,path,t,at_,early,get,found,route⟩ := (all site mem).borrow hit input_ loan_
  refine ⟨first,owner,sub,path,t,at_,early,get,found,route,?_⟩
  intro other nested inner here before after j expr base fields arg write_
  have apart := order.paths mem hit at_ nested here ⟨before,after⟩ (List.mem_of_getElem? arg) write_
  obtain ⟨root,slot,stored⟩ := ((all _ nested).address here).stored arg write_
  obtain ⟨ty,shape⟩ := FieldLoan.Route.typed stored.2
  exact ⟨root,slot,ty,stored,shape,apart.written,apart.typed (Address.ownerSlot_of_operand get) stored.1 route shape⟩

end Vive.Compiler.Correspondence.Framed
