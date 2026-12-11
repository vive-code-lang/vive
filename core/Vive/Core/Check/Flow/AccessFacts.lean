-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.SlotEffects
import Vive.Core.IR.Traversal
import Vive.Core.Result.Lists
import Vive.Core.Typing.Operands

/-! Operand tests performed by the source transfer. Each word and
    value read demands an occupied home. Updates and consuming reads
    require the absence of outstanding loans. -/
namespace Vive.Core.Check.Flow.AccessFacts

open Result

def Present (s : Live) (i : Nat) (live : Bool) := s[i]!.present = some live

def Free (s : Live) (i : Nat) := SlotState.hasLoan s i = false

def Fresh (c : TransferScope) (s : Live) (i : Nat) := (c.slot i).canForget = true ∨ Present s i false

def Word (s : Live) : Arg → Prop
  | .lit _ => True
  | .reg i => Present s i true

def Query (c : TransferScope) (s : Live) (r : IR.Role) (i : Nat) :=
  match r with
  | .read | .address => Present s i true
  | .write => Free s i ∧ Fresh c s i
  | .update | .take => Present s i true ∧ Free s i
  | .clear => (c.slot i).canForget ∧ Free s i
  | .actual => True

def Queries (c : TransferScope) (s : Live) (op : Op) :=
  op.foldOperands True (fun valid r i => valid ∧ Query c s r i) (fun valid w => valid ∧ Word s w)

theorem Queries.operands (h : Queries c s op) :
    (∀ i ∈ (Typing.operands op).2, Present s i true) ∧ (∀ p ∈ (Typing.operands op).1, Query c s p.1 p.2) := by
  revert h
  apply Operation.foldOperands_rel op (fun (ok : Prop) (xs : List (IR.Role × Nat) × List Nat) =>
    ok → (∀ i ∈ xs.2, Present s i true) ∧ (∀ p ∈ xs.1, Query c s p.1 p.2))
  · simp
  · intro r i prev xs checked ok
    obtain ⟨a,b⟩ := checked ok.1
    exact ⟨a,List.forall_mem_cons.mpr ⟨ok.2,b⟩⟩
  · intro w prev xs checked ok
    obtain ⟨a,b⟩ := checked ok.1
    cases w
    case lit => exact ⟨a,b⟩
    case reg => exact ⟨List.forall_mem_cons.mpr ⟨ok.2,a⟩,b⟩

theorem required {u : Unit} (h : requireState d s i side = .ok u) : Present s i side := requireState_iff.mp h

theorem unheld {u : Unit} (h : ((if SlotState.hasLoan s i then throw e else pure ()) : Result Unit) = .ok u) : Free s i := by
  split at h
  · contradiction
  exact Bool.eq_false_iff.mpr (by assumption)

theorem writable {u : Unit} (h : newValue c.decl c.slot s i = .ok u) : Fresh c s i := by
  unfold newValue at h
  split at h
  · exact .inl (by assumption)
  exact .inr (required h)

theorem available {u : Unit} (h : requireAvailable c pc (SlotState.hasLoan s) s i = .ok u) : Free s i :=
  unheld h

theorem exclusive {u : Unit} (h : requireExclusive c pc (SlotState.hasLoan s) s i = .ok u) :
    Present s i true ∧ Free s i := by
  obtain ⟨_,present,free⟩ := bind_ok h
  exact ⟨required present,available free⟩

theorem fresh {u : Unit} (h : requireFresh c pc (SlotState.hasLoan s) s i = .ok u) :
    Free s i ∧ Fresh c s i := by
  obtain ⟨_,free,present⟩ := bind_ok h
  exact ⟨available free,writable present⟩

theorem word {u : Unit} (h : readWord d slot s w = .ok u) : Word s w := by
  cases w
  case lit => trivial
  case reg =>
    obtain ⟨_,_,h⟩ := bind_ok h
    exact required h

def simple : Op → Bool
  | .returnOctets .. | .object (.restore ..) | .endLoans .. | .bank .cleanup
  | .object (.popPrefix ..) | .take .. | .stake .. | .compactNext .. | .compactNextBack .. | .reverseRange ..
  | .fromWords .. | .caseOf .. | .pack .. | .unpack .. | .inject .. | .call .. => false
  | _ => true

def slot (c : TransferScope) (s : Live) (r : IR.Role) (i : Nat) : StateM Prop Nat :=
  fun prev => (i,prev ∧ Query c s r i)

def arg (s : Live) (w : Arg) : StateM Prop Arg := fun prev => (w,prev ∧ Word s w)

theorem probes : Queries c s op = ((op.traverse (slot c s) (arg s)).run True).2 := rfl

private theorem runBind (a : StateM Prop α) (f : α → StateM Prop β) (b : Prop) :
    (a >>= f).run b = (f (a.run b).1).run (a.run b).2 := rfl

private theorem runPure (a : α) (b : Prop) : (pure a : StateM Prop α).run b = (a,b) := rfl

private theorem runSlot (c s r i b) : (slot c s r i).run b = (i,b ∧ Query c s r i) := rfl

private theorem runArg (s w b) : (arg s w).run b = (w,b ∧ Word s w) := rfl

theorem eachM {xs : List α} {f : α → Result Unit} {u : Unit} (h : xs.forM f = .ok u) :
    ∀ x ∈ xs, f x = .ok () := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    change (f x >>= fun _ => xs.forM f) = .ok u at h
    obtain ⟨_,head,tail⟩ := bind_ok h
    exact List.forall_mem_cons.mpr ⟨head,ih tail⟩

theorem many {f : α → StateM Prop β} {p : Prop} (xs : List α)
    (all : ∀ x ∈ xs, ∀ t : Prop, t → ((f x).run t).2) (init : p) : ((xs.mapM f).run p).2 := by
  induction xs generalizing p with
  | nil => exact init
  | cons x xs ih =>
    rw [List.mapM_cons]
    simp only [runBind,runPure]
    exact ih (fun v hv => all v (List.mem_cons_of_mem _ hv)) (all x List.mem_cons_self _ init)

private theorem window_words (run : transfer c pc held_ s (.call name ts args windows) = .ok out) :
    ∀ w ∈ windows, Word s w.start ∧ Word s w.count := by
  obtain ⟨_,tested,_⟩ := bind_ok run
  refine each tested ?_
  intro v prev ack checked
  obtain ⟨_,start,checked⟩ := bind_ok checked
  obtain ⟨_,count,done⟩ := bind_ok checked
  exact ⟨⟨_,(Except.ok.inj done).symm⟩,word start,word count⟩

theorem call (run : transfer c pc held_ s (.call name ts args windows) = .ok out) : Queries c s (.call name ts args windows) := by
  simp only [probes,Operation.traverse,runBind,runPure]
  refine many windows ?_ (many args ?_ True.intro)
  · intro v hv t ok
    have w := window_words run v hv
    exact ⟨⟨ok,w.1⟩,w.2⟩
  exact fun _ _ _ ok => ⟨ok,trivial⟩

theorem primitive (one : simple op) :
    Ensures (fun _ => Queries c s op) (transfer c pc (SlotState.hasLoan s) s op) := by
  cases op
  case' bank a | protocol a | destination a | object a => cases a
  case' host a =>
    cases a
    case' get _ _ i => cases i
  case' scalar dst expr =>
    cases expr
    case' integer _ a b => cases a <;> cases b
    case' octetOfWord a | fromBits _ a | ofWord _ a => cases a
  case' openWindow w =>
    obtain ⟨d,src,i,k,series⟩ := w
    cases series
  all_goals try contradiction
  all_goals simp only [probes,Operation.traverse,ScalarOp.traverse,Option.mapM,runBind,runPure,runSlot,runArg,true_and,Query]
  all_goals dsimp only [transfer]
  case' clear | protocol.recvWord => split
  all_goals simp only [bind_assoc,ensures_bind,ensures_pure,ensures_throw,HostView.Operation.reads,HostView.Operation.destination,ScalarOp.inputs,List.filterMap,List.forM]
  all_goals intros
  case host.table =>
    refine many _ ?_ ⟨fresh (by assumption),required (by assumption)⟩
    intro i hi prev ok
    exact ⟨ok,required (eachM (f := fun j => requireState c.decl s j true) (by assumption) i hi)⟩
  case protocol.sendWord => exact word (by assumption)
  case clear.isFalse => contradiction
  -- Match readWord first. Scalar expressions check register occupancy directly.
  all_goals
    simp (disch := assumption) only [↓word,Word,required,fresh,exclusive,available,true_and,and_true] <;> assumption

end Vive.Core.Check.Flow.AccessFacts
