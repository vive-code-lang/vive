-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.Transfers.Return
import Vive.Core.Reference.Provider.ABI
import Vive.Core.Reference.ElementLoan
import Vive.Core.CallFrameProof
import Vive.Analysis.Reachable

/-! Discharge omitted-write obligations from the reached callee bodies.
    Forwarded operands can lead to cycles and opaque providers. -/
namespace Vive.Core.Native
namespace Transfers
open Reference Analysis.Reachable

abbrev Formal := String × Nat

private abbrev projected (ws : List CallWindow) := ws.map (·.position)

abbrev forwards := CallFrame.targets projected

def preserves (i : Nat) : Instr → Bool
  | .step (.call ..) .. => true
  | .step (.restore _ _ _ _ false) .. => true
  | .step op .. => ScalarInputs.primitiveKeeps i op
  | _ => true

/-- Scheduled bank operations use the callee's original input layout. -/
def preservesInput (d : Proc) (i : Nat) : Instr → Bool
  | .step (.bank cmd) .. => ScalarInputs.formalKeeps d i (.bank cmd)
  | site => preserves i site

open Foreign (promised)

private def dependencies (key : Formal) : Option (CheckedProc × (Nat → Bool) × (Nat → List Formal)) → Result (List Formal)
  | none => .error s!"{key.1}: no procedure for the proposed argument transfer"
  | some (q,keeps,targets) =>
    if (!q.decl.nativeLeaf.isSome || keeps key.2) && q.code.all (preservesInput q.decl key.2) then
      .ok (targets key.2)
    else .error s!"{key.1}: could not prove that argument {key.2} retains its value"

def children (p : Checked) (key : Formal) : Result (List Formal) :=
  dependencies key ((p.findProc? key.1).map fun q =>
    (q,promised q.decl,fun i => q.code.toList.flatMap (forwards i)))

private def batch (p : Checked) : {read // read = children p} :=
  let prepare (q : CheckedProc) := deferredIndex fun _ =>
    let uses := CallFrame.uses q.code projected
    let keeps := if q.decl.nativeLeaf.isSome then (Foreign.promises q.decl q.decl.args.length).val else promised q.decl
    (q,keeps,fun i => uses[i]?.getD [])
  let workers := deferredIndex fun _ => p.indexByName prepare
  ⟨fun key => dependencies key (workers.get[key.1]?.map Thunk.get), by
    funext key
    simp only [workers,deferredIndex,Thunk.get,p.indexByName_eq,Option.map_map,children]
    congr 2
    funext q
    simp only [Function.comp_apply,prepare,deferredIndex,Thunk.get,CallFrame.uses_eq,forwards,(Foreign.promises q.decl _).property,ite_self]⟩

structure Retention (p : Checked) (seeds : List Formal) where
  claims : List Formal
  checked : reachableFromRoots seeds (children p) = .ok claims

def Retention.inspect (p : Checked) (needed : List Formal) : Result (Retention p needed) :=
  let read := batch p
  match h : reachableFromRoots needed read.val with
  | .ok claims => .ok ⟨claims,read.property ▸ h⟩
  | .error why => .error why

theorem Retention.seed (c : Retention p seeds) (h : item ∈ seeds) : item ∈ c.claims :=
  ((reachableFromRoots_exact c.checked).2.1 item).mpr (.root h)

theorem Retention.accepted (c : Retention p seeds) (claim : (n,i) ∈ c.claims)
    (found : p.findProc? n = some q) :
    (q.decl.nativeLeaf.isSome → promised q.decl i) ∧ q.code.all (preservesInput q.decl i) ∧
      ∀ f ∈ q.code.toList.flatMap (forwards i), f ∈ c.claims := by
  obtain ⟨_,ok,covered⟩ := (reachableFromRoots_exact c.checked).2.2 _ claim
  simp only [children,found,Option.map,dependencies] at ok
  split at ok
  · rename_i permit
    cases Except.ok.inj ok
    obtain ⟨ifLeaf,local_⟩ := Bool.and_eq_true_iff.mp permit
    exact ⟨fun h => by simpa [h] using ifLeaf,local_,covered⟩
  · contradiction

theorem forwarding {q : CheckedProc} {pc : Nat}
    (site : q.code[pc]? = some (.step (.call name ts args ws) yes no))
    (pos : (i,j) ∈ args.zipIdx) (whole : ∀ w ∈ ws, w.position ≠ j) :
    (name,j) ∈ q.code.toList.flatMap (forwards i) := by
  apply List.mem_flatMap.mpr
  refine ⟨_,Array.mem_toList.mpr (Array.mem_of_getElem? site),?_⟩
  have free : j ∉ projected ws := by simpa [projected] using whole
  exact List.mem_filterMap.mpr ⟨(i,j),pos,by simp [free]⟩

theorem Retention.called (c : Retention p seeds) (claim : (n,i) ∈ c.claims)
    (found : p.findProc? n = some q) {pc : Nat}
    (site : q.code[pc]? = some (.step (.call name ts args ws) yes no))
    (pos : (i,j) ∈ args.zipIdx) (whole : ∀ w ∈ ws, w.position ≠ j) : (name,j) ∈ c.claims := by
  exact (c.accepted claim found).2.2 _ (forwarding site pos whole)

/-- The provider supplies only the positions reached from omitted
    writes. For linked libraries these must be declared retained. -/
def Retention.supply (c : Retention p seeds) : Provider.Supply := fun d args _ returned =>
  args.size ≤ returned.size ∧ ∀ j, (d.name,j) ∈ c.claims → returned[j]! = args[j]!

theorem Retention.staged {staged : Slots} (c : Retention p seeds) (found : p.findProc? q.decl.name = some q)
    (leaf : q.decl.nativeLeaf.isSome) (arity : args.size = q.decl.args.length) :
    c.supply q.decl args ok (Provider.commit q.decl args staged ok) := by
  refine ⟨by simp [Provider.commit,arity],?_⟩
  intro j claim
  have h := (c.accepted claim found).1 leaf
  unfold promised at h
  obtain ⟨_,live⟩ := Bool.and_eq_true_iff.mp h
  cases slot : q.decl.args[j]? <;> simp [slot] at live
  rw [Provider.commit_at slot]
  cases ok <;> simp [live.1.1,live.1.2,live.2]

theorem primitive (safe : preserves i (.step op y z) = true)
    (ran : runOp policy slots m op = .ok out) : out.slots[i]? = slots[i]? := by
  unfold preserves at safe
  split at safe
  · rename_i eq
    cases eq; cases ran
  · rename_i eq
    cases eq
    obtain ⟨_,_,_,same⟩ := Reference.ElementLoan.restored ran
    rw [show out.slots = slots from same]
  · rename_i excluded eq
    cases eq
    exact ScalarInputs.primitive_keeps ran safe
  · rename_i impossible
    exact (impossible _ _ _ rfl).elim

theorem primitiveInput (safe : preservesInput d i (.step op y z) = true)
    (ran : runOp policy slots m op = .ok out) : out.slots[i]? = slots[i]? := by
  apply primitive (y := y) (z := z) _ ran
  cases op <;> first | exact safe | cases ran

theorem scheduled (safe : preserves i (.step op y z) = true)
    (obs : Provider.Observed d op s ok out) : out[i]? = s[i]? := by
  exact ScalarInputs.scheduled_keeps obs (by cases obs <;> first | exact safe | contradiction)

private theorem scheduledInput (safe : preservesInput d i (.step op y z) = true)
    (obs : Provider.Observed d op s ok out) : out[i]? = s[i]? := by
  exact ScalarInputs.scheduled_keeps obs (by cases obs <;> exact safe)

theorem caller (prepared : prepareCall s xs ws = .ok (some (actual,parents)))
    (cover : i ∈ xs → actual.size ≤ returned.size ∧ ∀ j : Nat, (i,j) ∈ xs.zipIdx →
      (∀ w ∈ ws, w.position ≠ j) → returned[j]! = actual[j]!) :
    (restoreArgs (moveArgs s xs) xs (restoreParents parents returned))[i]? = s[i]? := by
  apply Range.restore_preserves_slot
  intro j pair
  have arg := List.mem_zipIdx_iff_getElem?.mp pair
  obtain ⟨room,held⟩ := cover (List.mem_of_getElem? arg)
  have bound : j < actual.size := by rw [prepare_size prepared]; exact (List.getElem?_eq_some_iff.mp arg).1
  exact restore_retained prepared arg (Nat.lt_of_lt_of_le bound room) (held j pair)

theorem input_eq {actual returned : Slots} (inside : i < actual.size) (eq : returned[i]? = (entrySlots q actual)[i]?) :
    returned[i]! = actual[i]! := by
  rw [CallInventory.value_eq_join,eq,entrySlots_arg inside,←CallInventory.value_eq_join]

/-- A native reply must retain the requested formals when the call
    receives a tracked caller slot. It can be a local byte window. -/
def Retention.Covers (c : Retention p seeds) (supplied : Provider.Supply) (callers := c.claims) :=
  ∀ {n i q} {pc : Nat} {name types args windows yes no callee leaf},
    (n,i) ∈ callers → p.findProc? n = some q →
    q.code[pc]? = some (.step (.call name types args windows) yes no) → i ∈ args →
    p.findProc? name = some callee → callee.decl.nativeLeaf = some leaf →
    ∀ {actual ok returned}, supplied callee.decl actual ok returned → c.supply callee.decl actual ok returned

/-- Retention is derived by induction on the real call history. A
    forwarding cycle needs no termination hypothesis. -/
theorem Retention.keptWith (c : Retention p seeds) (cover : c.Covers supplied)
    (history : Provider.History p policy supplied q start pc values) :
    ∀ {n i}, (n,i) ∈ c.claims → p.findProc? n = some q → values[i]? = start[i]? := by
  induction history with
  | entry => intros; rfl
  | jump _ _ ih | denied _ _ _ ih | windowRefused _ _ _ ih => exact @ih
  | scheduled _ site raw ih =>
    intro n i claim found
    have safe := (c.accepted claim found).2.1
    have checked := Array.all_eq_true'.mp safe _ (Array.mem_of_getElem? site)
    exact (scheduledInput checked raw).trans (ih claim found)
  | op _ site raw ih =>
    intro n i claim found
    have safe := (c.accepted claim found).2.1
    have checked := Array.all_eq_true'.mp safe _ (Array.mem_of_getElem? site)
    exact (primitiveInput checked raw).trans (ih claim found)
  | call _ site prepared hit before _ ih sub =>
    intro n i claim found
    refine (caller prepared (fun _ => ⟨by rw [before.frame_size]; simp [entrySlots],?_⟩)).trans (ih claim found)
    intro j pos plain
    have needed := c.called claim found site pos plain
    have kept := sub needed (by rwa [Checked.findProc?_eq])
    have inside := (List.getElem?_eq_some_iff.mp (List.mem_zipIdx_iff_getElem?.mp pos)).1
    exact input_eq (by rw [prepare_size prepared]; exact inside) kept
  | native _ site prepared hit leaf given ih =>
    intro n i claim found
    refine (caller prepared ?_).trans (ih claim found)
    intro used
    have reply := cover claim found site used (by rwa [Checked.findProc?_eq]) leaf given
    refine ⟨reply.1,?_⟩
    intro j pos plain
    apply reply.2
    have name := List.find?_some hit
    simp only [beq_iff_eq] at name
    rw [name]
    exact c.called claim found site pos plain

theorem Retention.kept (c : Retention p seeds) (history : Provider.History p policy c.supply q start pc values) :
    ∀ {n i}, (n,i) ∈ c.claims → p.findProc? n = some q → values[i]? = start[i]? := by
  intro n i claim found
  exact c.keptWith (by unfold Covers; intros; assumption) history claim found

theorem Retention.returned {returned : Slots} (c : Retention p seeds) (found : p.findProc? name = some q)
    (needed : ∀ j ∈ positions, j < args.size ∧ (name,j) ∈ c.claims)
    (path : Provider.History p policy c.supply q (entrySlots q args) pc returned) :
    Holds positions args returned := by
  refine ⟨by rw [path.frame_size]; simp [entrySlots],?_⟩
  intro j h
  obtain ⟨inside,claim⟩ := needed j h
  exact input_eq inside (c.kept path claim found)

end Transfers
end Vive.Core.Native
