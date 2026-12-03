-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.IR.Declarations

/-! The name-based policy considers all registered implementations.
    An unbound signature is itself a source of uncertainty. -/
namespace Vive.Core.CallPolicy.Methods

abbrev Graph := List String × List (String × String)

private def add (g : Graph) (row : String × ProcedureBindings) : Graph :=
  let (name,b) := row
  let missing := if !b.hasDefault && b.targets.isEmpty && b.receivers.isEmpty && b.families.isEmpty
    then name :: g.1 else g.1
  (missing,b.implementations.foldl (fun edges target => (name,target) :: edges) g.2)

def collect (table : MethodTable) : Graph := table.foldl add ([],[])

/-- A declaration whose callee can depend on the selected tuple. -/
def choices (table : MethodTable) := table.filterMap fun (name,b) =>
  if !b.hasDefault || !b.targets.isEmpty || !b.receivers.isEmpty || !b.families.isEmpty then some name else none

def Unbound (b : ProcedureBindings) : Prop :=
  b.hasDefault = false ∧ b.targets = [] ∧ b.receivers = [] ∧ b.families = []

def Missing (table : MethodTable) (name : String) : Prop :=
  ∃ b, (name,b) ∈ table ∧ Unbound b

def Registered (b : ProcedureBindings) (n : String) : Prop :=
  (∃ args, (args,n) ∈ b.targets) ∨ (∃ receiver, (receiver,n) ∈ b.receivers) ∨
    ∃ family impl, (family,impl) ∈ b.families ∧ impl.target = n

def Dispatch (table : MethodTable) (name target : String) : Prop :=
  ∃ b, (name,b) ∈ table ∧ Registered b target

theorem implementations (b : ProcedureBindings) : k ∈ b.implementations ↔ Registered b k := by
  simp [ProcedureBindings.implementations,Registered]

theorem Dispatch.choice (h : Dispatch table name target) : name ∈ choices table := by
  obtain ⟨b,mem,impl⟩ := h
  refine List.mem_filterMap.mpr ⟨(name,b),mem,?_⟩
  dsimp only
  split
  · rfl
  rename_i fixed
  have hit := (implementations b).mpr impl
  simp_all [ProcedureBindings.implementations]

private theorem first (g : Graph) : n ∈ (add g (a,b)).1 ↔ n ∈ g.1 ∨ (n = a ∧ Unbound b) := by
  simp only [add]
  split <;> simp_all [Unbound,or_comm,and_assoc]

theorem append_targets (targets : List α) (edges : List (α × α)) :
    (n,k) ∈ targets.foldl (fun acc target => (name,target)::acc) edges ↔
      (n,k) ∈ edges ∨ n = name ∧ k ∈ targets := by
  induction targets generalizing edges <;> simp_all [and_or_left,or_assoc,or_comm,or_left_comm]

private theorem second (g : Graph) :
    (n,k) ∈ (add g (a,b)).2 ↔ (n,k) ∈ g.2 ∨ (n = a ∧ Registered b k) := by
  simp only [add,append_targets,implementations]

private theorem folded (table : MethodTable) (init : Graph) :
    (∀ n, n ∈ (table.foldl add init).1 ↔ n ∈ init.1 ∨ Missing table n) ∧
    (∀ n k, (n,k) ∈ (table.foldl add init).2 ↔ (n,k) ∈ init.2 ∨ Dispatch table n k) := by
  induction table generalizing init with
  | nil => simp [Missing,Dispatch]
  | cons row rows ih =>
    obtain ⟨name,b⟩ := row
    obtain ⟨left,right⟩ := ih (add init (name,b))
    simp [List.foldl_cons,left,right,first,second,Missing,Dispatch,or_and_right,exists_or,or_assoc,and_assoc,exists_and_left]

theorem missing_iff (table : MethodTable) : n ∈ (collect table).1 ↔ Missing table n := by
  simpa [collect] using (folded table ([],[])).1 n

theorem dispatch_iff (table : MethodTable) : (n,k) ∈ (collect table).2 ↔ Dispatch table n k := by
  simpa [collect] using (folded table ([],[])).2 n k

end Vive.Core.CallPolicy.Methods
