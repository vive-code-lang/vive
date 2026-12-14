-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Framed.Grants.Projection
import Vive.Core.Reference.FrameOccupancy.Host
import Vive.Compiler.Correspondence.WindowCalls

/-! Identify the instruction that converted the supplied sequence
    or reference into a descriptor. A checked cut issues a descriptor
    only on its accepting edge. A whole reborrow is total. -/
namespace Vive.Compiler.Correspondence.Framed.Grants
open Core Reference
open Frame.Order (Actual Performs Event)

inductive Method where
  | shared
  | elements (extent : LoanExtent) (elem : Ty)
  | slice (first count : Arg)
  | view (first count : Arg) (opening : {v : ObjectShape.Opening // v.byElement})
  | bytes (first count : Arg)
  | span (first count : Arg)
  | whole
  deriving DecidableEq

def Method.window (size : Nat) := Method.bytes (.lit 0) (.reg size)

def Method.operation (d h : Nat) : Method → Op
  | .shared => .host (.shareBytes d h)
  | .elements n t => .lend d h n t
  | .slice a b => .openSlice d h a b
  | .span a b => .openSpan d h a b
  | .view a b opening => .object (.view d h a b opening.val)
  | .bytes a b => .openWindow ⟨d,h,a,b,none⟩
  | .whole => .object (.reborrow d h)

@[simp] def Method.bounds? : Method → Option (Arg × Arg)
  | .span a n | .slice a n | .view a n _ | .bytes a n => some (a,n)
  | _ => none

def Method.coordinates (m : Method) := m.bounds?.elim [] fun (a,n) => [a,n]

theorem Method.executed {method : Method}
    (accepted : Performs g dec policy s (method.operation d h) e true out) :
    ∃ m effect, runOp policy s m (method.operation d h) = .ok effect ∧ effect.ok = true ∧
      e = .primitive m effect ∧ effect.slots = out := by
  generalize eq : method.operation d h = op at *
  generalize flag : true = ok at accepted
  cases accepted with
  | primitive ran => exact ⟨_,_,ran,rfl,rfl,rfl⟩
  | scheduled a => cases a <;> cases method <;> cases eq
  | declined | denied => contradiction
  | returned => cases method <;> cases eq

def Method.issued (m : Method) (tag : Bool) := m.bounds?.isNone || tag

theorem Method.success {method : Method} (hit : method.issued tag)
    (step : Performs g d policy s (method.operation target holder) e tag t) : tag = true := by
  cases method <;> try exact hit
  all_goals
    cases step with
    | primitive raw =>
      first
      | obtain ⟨_,_,_,_,rfl⟩ := FrameOccupancy.Composition.shared_issued raw; rfl
      | obtain ⟨_,_,done⟩ := Result.bind_ok raw; cases done; rfl
    | scheduled no => cases no
    | denied no => contradiction

structure Route extends Place where
  target : Nat
  method : Method

namespace Route
variable {r : Route} {q : CheckedProc} {s t : Slots}
def op (r : Route) := r.method.operation r.target r.holder
def keys (r : Route) := (.reg r.slot : Arg) :: r.method.coordinates
def fixed (r : Route) (op : Op) := r.keys.all (Frame.Lifetime.stable op)

/-- An ordinary worker receives a child and returns the saved parent.
    With repeated actuals the last formal restores the slot. -/
private def retains (g : Checked) (i : Nat) (op : Op) : Bool :=
  Frame.Homes.stable op i || match op with
    | .call name _ ids ws =>
      ws.any (fun w => decide (Analysis.ListCounts.Last ids i w.position)) &&
        (g.findProc? name).any (·.decl.nativeLeaf.isNone)
    | _ => false

private theorem retained {op : Op} (took : Performs g dec policy s op event ok t)
    (room : i < s.size) (keep : retains g i op) : liveAt t i = liveAt s i := by
  simp only [retains,Bool.or_eq_true] at keep
  rcases keep with stable|held
  · exact Frame.Lifetime.unchanged (key:=.reg i) took stable
  split at held
  · rename_i name ts ids ws
    simp only [Bool.and_eq_true,List.any_eq_true,decide_eq_true_eq] at held
    obtain ⟨⟨w,hit,pos,last⟩,lookup⟩ := held
    cases target : g.findProc? name <;> simp only [target,Option.any] at lookup
    · contradiction
    · have same := took.parent target (Option.isNone_iff_eq_none.mp lookup) hit pos last room
      simp only [liveAt,same]
  · contradiction

def flow (r : Route) (g : Checked) (q : CheckedProc) (operand : Nat) : Consumer (Bool × Bool) :=
  let n := q.decl.slots.length
  ⟨operand,(decide r.toPlace.bare,false),fun op tag (source,prior) =>
    (r.toPlace.follow n op source, r.fixed op &&
      ((source && r.method.issued tag && decide (op = r.op)) || (prior && retains g r.target op))),Prod.snd⟩

abbrev Available (r : Route) (s t : Slots) := ∀ key ∈ r.keys, Frame.Lifetime.content s key = Frame.Lifetime.content t key

theorem Available.read (same : r.Available s t) : readPlace s r.slot r.path = readPlace t r.slot r.path := by
  have h : liveAt s r.slot = liveAt t r.slot := same (.reg _) (by simp [keys])
  rw [Custody.read_select,Custody.read_select,h]

theorem Available.holds {op : Op} (ran : Performs g d policy s op e ok t) (held : r.fixed op) : r.Available t s :=
  fun _ mem => Frame.Lifetime.unchanged ran (List.all_eq_true.mp held _ mem)

def Issued (r : Route) (g : Checked) (q : CheckedProc) (policy : RunPolicy) (start out : Slots) (log : List Event) :=
  ∃ pc before old y n m effect, Actual g q policy start pc before old ∧ q.code[pc]? = some (.step r.op y n) ∧
    runOp policy before m r.op = .ok effect ∧ effect.ok = true ∧ (old++[.primitive m effect]) <+: log ∧
    r.toPlace.Holds before ∧ r.Available out before ∧ liveAt out r.target = liveAt effect.slots r.target

private theorem follows (start_ : start.size = q.decl.slots.length) (bound : r.target < start.size) (run : Actual g q policy start pc s log) :
    ∃ mode, (r.flow g q operand).Seen g q pc mode ∧ (mode.1 = true → r.toPlace.Holds s) ∧
      (mode.2 = true → r.Issued g q policy start s log) := by
  induction run with
  | start => exact ⟨_,.initial,fun h => .inl (of_decide_eq_true h),fun no => (by contradiction)⟩
  | jump _ hit ih => obtain ⟨m,seen,left,right⟩ := ih; exact ⟨m,seen.jump hit,left,right⟩
  | @act i slots events op y n e tag t past hit perform ih =>
    obtain ⟨⟨i_,j⟩,seen,src,out⟩ := ih
    refine ⟨_,seen.act hit perform,?_,?_⟩
    · intro hold
      exact Place.Holds.next perform src (by rw [past.size,start_]; exact hold)
    · intro hold
      simp only [flow,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at hold
      have steady := Available.holds perform hold.1
      rcases hold.2 with ⟨⟨base,status⟩,rfl⟩|⟨prev,saved⟩
      · cases r.method.success status perform
        obtain ⟨m,effect,ran,ok,rfl,rfl⟩ := r.method.executed perform
        exact ⟨i,slots,events,y,n,m,effect,past,hit,ran,ok,by simp,src base,steady,rfl⟩
      · obtain ⟨pc,before,old,l,v,m,eff,path,at_,ran,ok,pref,ref,source,parent⟩ := out prev
        exact ⟨pc,before,old,l,v,m,eff,path,at_,ran,ok,pref.trans (List.prefix_append ..),ref,
          fun k p => (steady k p).trans (source k p),(retained perform (past.size.symm ▸ bound) saved).trans parent⟩
  | localTransfer _ no => contradiction

abbrev Valid (r : Route) (g : Checked) (q : CheckedProc) (operand := r.target) :=
  r.target < q.decl.slots.length ∧ (r.flow g q operand).Valid g q

def check (r : Route) (g : Checked) (q : CheckedProc) (operand := r.target) : Option (PLift (r.Valid g q operand)) := do
  if h : r.target < q.decl.slots.length then
    let ok ← ((r.flow g q operand).check g q "missing sequence loan").toOption
    return ⟨h,ok.down⟩
  none

theorem Valid.issued {pc : Nat} (h : r.Valid g q operand) (width : start.size = q.decl.slots.length)
    (run : Actual g q policy start pc s log) (call : q.code[pc]? = some (.step (.call name ts args ws) y n)) (use_ : operand ∈ args) :
    r.Issued g q policy start s log := by
  obtain ⟨_,seen,_,ready⟩ := follows (operand:=operand) width (width.symm ▸ h.1) run
  exact ready (h.2.accepts seen call use_)

end Route
end Vive.Compiler.Correspondence.Framed.Grants


