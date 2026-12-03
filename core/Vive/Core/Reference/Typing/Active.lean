-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Typing.Control
import Vive.Core.Reference.Typing.Resume

/-! Every active invocation has a typed program counter and a physical
    frame realizing the inferred context. A call transfers its actuals
    into a fresh activation and restores its caller on either exit. -/
namespace Vive.Core.Reference.Typed
open Typing
open FrameOccupancy.Composition (Inputs)

section
variable {resources : Resources}

def Instantiated (p : Checked) (root : String) (notes : Notes) : Prop :=
  ∀ {q pc name ts xs ws y z}, Visited p root notes q pc →
    q.code[pc]? = some (.step (.call name ts xs ws) y z) → ts = []

def Preservation [Resources] (p : Checked) (root : String) (notes : Notes) : Prop :=
  ∀ {q pc op y z}, Reached p root notes q pc → q.code[pc]? = some (.step op y z) →
    Preserves (env p q.decl notes.plan) op

/-- A native implementation is responsible for its declared exit and
    the physical types of its public return parameters on valid inputs. -/
def Reply [Resources] (rs : List Record) : Provider.Supply := fun d args ok slots =>
  Inputs rs d args → PromisedExit d args ok slots ∧ Parameters rs d (d.liveOnExit ok) slots

structure Active [Resources] (p : Checked) (root : String) (n : Notes) (policy : RunPolicy)
    (q : CheckedProc) (input : Slots) (pc : Nat) (slots : Slots) : Prop where
  position : Position p root n policy q input pc slots
  physical : Realizes (env p q.decl n.plan) (context n q pc).frame slots

theorem Active.extend {a b : Resources} (h : @Active a p root n policy q start pc s) (weak : a.Extension b) :
    @Active b p root n policy q start pc s := by
  obtain ⟨position, physical⟩ := h
  exact ⟨position, physical.extend weak⟩

theorem local_rule (typed : WellTyped p root n) (reachable : Reached p root n q pc) (fetch : q.code[pc]? = some ins) :
    Local (env p q.decl n.plan) (context n q pc) ins := by
  obtain ⟨_, _, _, got, _, rule, _⟩ := site typed reachable
  cases Option.some.inj (fetch.symm.trans got)
  exact rule

theorem local_operands (typed : WellTyped p root n) (reachable : Reached p root n q pc)
    (fetch : q.code[pc]? = some (.step op y z)) :
    let g := env p q.decl n.plan
    HasOperands g op ∧ Reads g (retire g (context n q pc).frame op) op := by
  cases local_rule typed reachable fetch with
  | step types reads => exact ⟨types, reads⟩

theorem Active.enter (typed : WellTyped p root n) (reach : Reached p root n q 0) (input : Inputs p.records q.decl args)
    (literals : Literals q.decl := by unfold Vive.Core.Reference.Typed.Literals; intros; trivial) :
    Active p root n policy q (entrySlots q args) 0 (entrySlots q args) :=
  ⟨Position.enter typed reach,
    (initial (typed.atProc q (reachable_typed typed reach).1).1.1 input literals).weaken (begins typed reach).1⟩

theorem Active.outputs (h : Active p root n policy q start pc s) (typed : WellTyped p root n)
    (fetch : q.code[pc]? = some (.ret ok)) : Parameters p.records q.decl (q.decl.liveOnExit ok) s := by
  cases local_rule typed h.position.reached fetch with
  | ret slots => exact h.physical.returned slots

private theorem find_callee {p : Checked} (lookup : p.procs.find? (·.decl.name == name) = some target) :
    p.findProc? name = some target := by rwa [Checked.findProc?_eq]

private theorem application (typed : WellTyped p root n) (reach : Reached p root n q pc)
    (fetch : q.code[pc]? = some (.step (.call name [] xs ws) y z))
    (lookup : p.procs.find? (·.decl.name == name) = some target) :
    let g := env p q.decl n.plan
    g.callee name = some target.decl ∧ Application g target.decl [] xs ws ∧
      Reads g (context n q pc).frame (.call name [] xs ws) := by
  obtain ⟨⟨⟨_, decl, app⟩, _⟩, reads⟩ := local_operands typed reach fetch
  have chosen : (env p q.decl n.plan).callee name = some target.decl := by
    simp only [env, find_callee lookup]
    rfl
  cases Option.some.inj (decl.symm.trans chosen)
  exact ⟨chosen, app, reads⟩

private theorem restore {ok : Bool} (typed : WellTyped p root n) (h : Active p root n policy q input pc s)
    (fetch : q.code[pc]? = some (.step (.call name [] xs ws) y z))
    (prep : prepareCall s xs ws = .ok (some (args, parents)))
    (lookup : p.procs.find? (·.decl.name == name) = some target)
    (promise : target.decl.fixedExit target.code → ok)
    (out : Parameters p.records target.decl (target.decl.liveOnExit ok) slots) :
    Realizes (env p q.decl n.plan) (context n q (if ok then y else z)).frame
      (restoreArgs (moveArgs s xs) xs (restoreParents parents slots)) := by
  obtain ⟨callee, app, read⟩ := application typed h.position.reached fetch lookup
  have sig := (typed.atProc _ (List.mem_of_find?_eq_some lookup)).1.1
  have after := h.physical.resume sig app callee read prep out
  exact after.weaken (flows typed h.position.reached fetch (call_next (find_callee lookup) promise)).1

theorem Active.jump (h : Active p root n policy q input pc s) (typed : WellTyped p root n)
    (dispatch : Dispatch p root n policy) (fetch : q.code[pc]? = some (.jump dst)) :
    Active p root n policy q input dst s :=
  ⟨(simulation typed dispatch).jump h.position fetch, h.physical.weaken (flows typed h.position.reached fetch .jump).1⟩

theorem Active.op {op : Op} (h : Active p root n policy q input pc s) (typed : WellTyped p root n)
    (dispatch : Dispatch p root n policy) (fetch : q.code[pc]? = some (.step op y z))
    (ran : runOp policy s m op = .ok out)
    (after : Realizes (env p q.decl n.plan) (advance (env p q.decl n.plan) (context n q pc) op out.ok).frame out.slots) :
    Active p root n policy q input (if out.ok then y else z) out.slots := by
  have next := primitive_next dispatch h.position fetch ran
  exact ⟨(simulation typed dispatch).op h.position fetch ran, after.weaken (flows typed h.position.reached fetch next).1⟩

theorem Active.preflight (h : Active p root n policy q input pc s) (typed : WellTyped p root n)
    (dispatch : Dispatch p root n policy) (fetch : q.code[pc]? = some (.step (.call name ts xs (w :: ws)) y z))
    (no : prepareCall s xs (w :: ws) = .ok none) : Active p root n policy q input z s :=
  ⟨(simulation typed dispatch).preflight h.position fetch no,
    h.physical.weaken (flows typed h.position.reached fetch (.preflight (by simp))).1⟩

theorem Active.arguments (h : Active p root n policy q input pc s) (typed : WellTyped p root n)
    (concrete : Instantiated p root n)
    (fetch : q.code[pc]? = some (.step (.call name ts xs ws) y z))
    (prep : prepareCall s xs ws = .ok (some (values, parents)))
    (lookup : p.procs.find? (·.decl.name == name) = some target) :
    Inputs p.records target.decl values := by
  cases concrete h.position.toVisited fetch
  obtain ⟨callee, app, reads⟩ := application typed h.position.reached fetch lookup
  exact h.physical.arguments app callee reads prep

theorem Active.call (h : Active p root n policy q input pc s) (typed : WellTyped p root n)
    (dispatch : Dispatch p root n policy) (concrete : Instantiated p root n)
    (fetch : q.code[pc]? = some (.step (.call name ts xs ws) y z))
    (prep : prepareCall s xs ws = .ok (some (values, parents)))
    (lookup : p.procs.find? (·.decl.name == name) = some target)
    (ordinary : target.decl.nativeLeaf.isSome = false) (literals : Literals target.decl) :
    Active p root n policy target (entrySlots target values) 0 (entrySlots target values) ∧
      ∀ r, resources.Extension r → ∀ ok result,
        Provider.Invariant.Exit (@Active r p root n policy) target (entrySlots target values) ok result →
        @Active r p root n policy q input (if ok then y else z)
          (restoreArgs (moveArgs s xs) xs (restoreParents parents result)) := by
  cases concrete h.position.toVisited fetch
  obtain ⟨pos, cont⟩ := (simulation typed dispatch).call h.position fetch prep lookup ordinary
  refine ⟨.enter typed pos.reached (h.arguments typed concrete fetch prep lookup) literals, ?_⟩
  rintro r ext ok slots ⟨pc, done, ret⟩
  have impl := (reachable_typed typed done.position.reached).2.1
  exact ⟨cont ok slots ⟨pc, done.position, ret⟩,
    restore typed (h.extend ext) fetch prep lookup (returns_promised impl ret) (done.outputs typed ret)⟩

theorem Active.foreign {result : Slots} (h : Active p root n policy q input pc s) (typed : WellTyped p root n)
    (dispatch : Dispatch p root n policy) (concrete : Instantiated p root n)
    (fetch : q.code[pc]? = some (.step (.call name ts xs ws) y z))
    (prep : prepareCall s xs ws = .ok (some (values, parents)))
    (lookup : p.procs.find? (·.decl.name == name) = some target)
    (leaf : target.decl.nativeLeaf = some native)
    (promise : PromisedExit target.decl values ok result)
    (slots : Parameters p.records target.decl (target.decl.liveOnExit ok) result) :
    Active p root n policy q input (if ok then y else z)
      (restoreArgs (moveArgs s xs) xs (restoreParents parents result)) := by
  cases concrete h.position.toVisited fetch
  have valid := leaf_promised typed (List.mem_of_find?_eq_some lookup) leaf promise
  exact ⟨(simulation typed dispatch).foreign h.position fetch prep lookup leaf promise,
    restore typed h fetch prep lookup valid slots⟩

end

theorem physical_simulation (typed : WellTyped p root n) (dispatch : Dispatch p root n policy)
    (concrete : Instantiated p root n) (preserves : Preservation p root n) :
    Provider.Simulation p policy (Reply p.records) (Active p root n policy) where
  jump h fetch := h.jump typed dispatch fetch
  op h fetch ran := by
    obtain ⟨types, reads⟩ := local_operands typed h.position.reached fetch
    exact h.op typed dispatch fetch ran (preserves h.position.reached fetch (h.physical.retire _) types reads ran)
  preflight h fetch no := h.preflight typed dispatch fetch no
  call h fetch prep lookup ordinary := by
    obtain ⟨entry, ret⟩ := h.call typed dispatch concrete fetch prep lookup ordinary (by unfold Literals; intros; trivial)
    exact ⟨entry, ret _ (.refl _)⟩
  foreign h fetch prep lookup leaf reply := by
    obtain ⟨promise, slots⟩ := reply (h.arguments typed concrete fetch prep lookup)
    exact h.foreign typed dispatch concrete fetch prep lookup leaf promise slots

theorem prefix_active (typed : WellTyped p root n) (dispatch : Dispatch p root n policy)
    (concrete : Instantiated p root n) (preserves : Preservation p root n)
    (lookup : p.findProc? root = some q) (inputs : Inputs p.records q.decl args)
    (supplied : Provider.Supplies p oracle (Reply p.records))
    (run : Provider.Prefix p policy oracle q args m host f stack mem state) :
    ∃ input, Active p root n policy f.proc input f.pc f.slots :=
  (physical_simulation typed dispatch concrete preserves).prefix_ supplied (.enter typed (.enter lookup) inputs) run

theorem return_active (typed : WellTyped p root n) (dispatch : Dispatch p root n policy)
    (concrete : Instantiated p root n) (preserves : Preservation p root n)
    (lookup : p.findProc? root = some q) (inputs : Inputs p.records q.decl args)
    (supplied : Provider.Supplies p oracle (Reply p.records))
    (run : Provider.Execution p policy oracle (Machine.frame q args) [] m host (.returned ok slots) mem state) :
    ∃ pc, Active p root n policy q (entrySlots q args) pc slots ∧ q.code[pc]? = some (.ret ok) :=
  (physical_simulation typed dispatch concrete preserves).returned supplied (.enter typed (.enter lookup) inputs) run

end Vive.Core.Reference.Typed
