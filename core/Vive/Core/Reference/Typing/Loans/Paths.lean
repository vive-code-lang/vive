-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Typing.Loans.Projection
import Vive.Core.Reference.Typing.Loans.Restore
import Vive.Core.Reference.Typing.Preservation

/-! Track direct loan ancestry through every reachable invocation, including
    recursive calls. A procedure with named reference or slice results must
    satisfy the direct-projection rule at its reached sites. The callee's
    subpath is joined to the caller's path at a concrete actual argument. -/
namespace Vive.Core.Reference.Typed.Loans
open Typing
open FrameOccupancy.Composition (Inputs)

def DirectSites (p : Checked) (root : String) (n : Notes) (q : CheckedProc) :=
  ∀ {pc op y z}, Reached p root n q pc → q.code[pc]? = some (.step op y z) → Direct (env p q.decl n.plan) op

def DirectReturns (p : Checked) (root : String) (n : Notes) := ∀ q, NamedResult q.decl → DirectSites p root n q

theorem DirectBody.sites (h : DirectBody p q) : DirectSites p root n q := by
  intro pc op y z _ ins
  have site_ := h _ (List.mem_of_getElem? (i:=pc) (by simpa using ins))
  change Direct (env p q.decl {}) op at site_
  exact site_

theorem DirectCode.valid (h : DirectCode p) (typed : WellTyped p root n) : DirectReturns p root n :=
  fun q named _ _ _ _ reach ins => (h q (Typing.reachable_typed typed reach).1 named).sites reach ins

structure Outcome [Resources] (rs : List Record) (d : Proc) (input : Slots) (ok : Bool) (slots : Slots) : Prop where
  typed : Parameters rs d (d.liveOnExit ok) slots
  kept : Same d input slots
  from_ : ReturnsFrom d input ok slots

/-- The foreign supplier owes the descriptor guarantee on well-typed inputs. -/
def Answers (rs : List Record) : Provider.Supply := fun d args ok slots =>
  Inputs rs d args → PromisedExit d args ok slots ∧ Outcome rs d args ok slots

structure Ancestry [Resources] (p : Checked) (root : String) (n : Notes) (policy : RunPolicy)
    (q : CheckedProc) (start : Slots) (pc : Nat) (s : Slots) : Prop where
  active : Active p root n policy q start pc s
  kept : Kept q.decl start (context n q pc).frame s
  links : DirectSites p root n q → Links (env p q.decl n.plan) (context n q pc).frame s

theorem Ancestry.extend {r t : Resources} (h : @Ancestry r p root n policy q start pc s) (weak : r.Extension t) :
    @Ancestry t p root n policy q start pc s := by
  obtain ⟨active,kept,links⟩ := h
  exact ⟨active.extend weak,kept,links⟩

variable {r : Resources}

theorem Ancestry.tracked (h : Ancestry p root n policy q start pc s) : Tracked p root n policy q start pc s :=
  ⟨h.active.position,h.kept⟩

private theorem Kept.names (old : Kept d start f before) (next : Kept d start f' after) (sig : Signature (env p d plan)) :
    KeptNames (env p d plan) before after := (old.between next).names (g:=env p d plan) sig

theorem Ancestry.entry (typed : WellTyped p root n) (init : Active p root n policy q start 0 start) :
    Ancestry p root n policy q start 0 start := by
  have reach := init.position.reached
  have sig := (typed.atProc _ (Typing.reachable_typed typed reach).1).1.1
  exact ⟨init,(Tracked.entry typed init.position).2,fun _ => (Links.entry sig).weaken (begins typed reach).1⟩

theorem Ancestry.outcome {args : Slots} (h : Ancestry p root n policy q (entrySlots q args) pc slots)
    (typed : WellTyped p root n) (valid : DirectReturns p root n) (arity : args.size = q.decl.args.length)
    (exit_ : q.code[pc]? = some (.ret ok)) : Outcome p.records q.decl args ok slots := by
  refine ⟨h.active.outputs typed exit_,h.kept.same.entry arity,?_⟩
  refine ReturnsFrom.entry (q:=q) ?_ arity
  intro i dst formal read named live value held
  have sig := (typed.atProc _ (Typing.reachable_typed typed h.active.position.reached).1).1.1
  have paths := h.links (valid q ⟨dst,List.mem_of_getElem? formal,read,named⟩)
  cases local_rule typed h.active.position.reached exit_ with
  | ret ret => exact Links.returned (g:=env p q.decl n.plan) paths sig ret h.kept.same formal read named live value held

private theorem Ancestry.resume {ok : Bool} (h : @Ancestry r p root n policy q start pc s)
    (typed : WellTyped p root n) (concrete : Instantiated p root n)
    (fetch : q.code[pc]? = some (.step (.call name ts xs ws) y z))
    (prep : prepareCall s xs ws = .ok (some (args,views)))
    (found : p.procs.find? (·.decl.name == name) = some target)
    (promised : target.decl.fixedExit target.code → ok) (result_ : @Outcome r p.records target.decl args ok slots) :
    let after := restoreArgs (moveArgs s xs) xs (restoreParents views slots)
    let next := if ok then y else z
    @Active r p root n policy q start next after → Tracked p root n policy q start next after →
      @Ancestry r p root n policy q start next after := by
  dsimp only
  intro real carried
  refine ⟨real,carried.2,fun sites => ?_⟩
  cases concrete h.active.position.toVisited fetch
  have reach := h.active.position.reached
  have caller := (typed.atProc _ (Typing.reachable_typed typed reach).1).1.1
  have callee := (typed.atProc _ (List.mem_of_find?_eq_some found)).1.1
  obtain ⟨which,app,reads⟩ := call_operands typed reach fetch found
  have kept := h.kept.names carried.2 caller
  have out := (h.links sites).resume h.active.physical callee app which reads prep result_.kept result_.from_ kept
  rw [←Checked.findProc?_eq] at found
  exact out.weaken (flows typed reach fetch (call_next found promised)).1

theorem Ancestry.follow (h : Ancestry p root n policy q start pc s) (typed : WellTyped p root n)
    (active : Active p root n policy q start next s)
    (fit : Fits (env p q.decl n.plan) (context n q pc).frame (context n q next).frame) :
    Ancestry p root n policy q start next s := by
  have member := (Typing.reachable_typed typed h.active.position.reached).1
  exact ⟨active,h.kept.weaken typed member fit,fun sites => (h.links sites).weaken fit⟩

theorem Ancestry.jump (h : Ancestry p root n policy q start pc s) (typed : WellTyped p root n)
    (dispatch : Dispatch p root n) (fetch : q.code[pc]? = some (.jump dst)) : Ancestry p root n policy q start dst s :=
  h.follow typed (h.active.jump typed dispatch fetch) (flows typed h.active.position.reached fetch .jump).1

theorem Ancestry.preflight (h : Ancestry p root n policy q start pc s) (typed : WellTyped p root n)
    (dispatch : Dispatch p root n) (fetch : q.code[pc]? = some (.step (.call name ts xs (w :: ws)) y z))
    (no : prepareCall s xs (w :: ws) = .ok none) : Ancestry p root n policy q start z s :=
  h.follow typed (h.active.preflight typed dispatch fetch no) (flows typed h.active.position.reached fetch (.preflight (by simp))).1

theorem Ancestry.step (h : @Ancestry r p root n policy q start pc s)
    (typed : WellTyped p root n) (dispatch : Dispatch p root n) (concrete : Instantiated p root n)
    (fetch : q.code[pc]? = some (.step op y z)) (ran : runOp policy s m op = .ok out)
    (after : @Active r p root n policy q start (if out.ok then y else z) out.slots) :
    @Ancestry r p root n policy q start (if out.ok then y else z) out.slots := by
  have held := ((tracking typed dispatch concrete).op h.tracked fetch ran).2
  refine ⟨after,held,fun sites => ?_⟩
  have reach := h.active.position.reached
  have rule := Rule.ofSite typed reach fetch
  have names := h.kept.names held rule.sig
  have out := (h.links sites).retire.primitive rule (sites reach fetch) (h.active.physical.retire _) names ran
  exact out.weaken (flows typed reach fetch (primitive_next h.active.position fetch ran)).1

theorem Ancestry.call (h : @Ancestry r p root n policy q start pc s)
    (typed : WellTyped p root n) (dispatch : Dispatch p root n) (concrete : Instantiated p root n)
    (valid : DirectReturns p root n) (fetch : q.code[pc]? = some (.step (.call name ts xs ws) y z))
    (prep : prepareCall s xs ws = .ok (some (args,views))) (found : p.procs.find? (·.decl.name == name) = some target)
    (ordinary : target.decl.nativeLeaf.isSome = false) (literals : @Literals r target.decl) :
    @Ancestry r p root n policy target (entrySlots target args) 0 (entrySlots target args) ∧
      ∀ t, r.Extension t → ∀ ok slots,
        Provider.Invariant.Exit (@Ancestry t p root n policy) target (entrySlots target args) ok slots →
        @Ancestry t p root n policy q start (if ok then y else z)
          (restoreArgs (moveArgs s xs) xs (restoreParents views slots)) := by
  have arity := (h.active.arguments typed concrete fetch prep found).arity
  obtain ⟨child,restore⟩ := h.active.call typed dispatch concrete fetch prep found ordinary literals
  obtain ⟨_,track⟩ := (tracking typed dispatch concrete).call h.tracked fetch prep found ordinary
  refine ⟨.entry typed child,?_⟩
  rintro t weak ok slots ⟨pc,done,exit_⟩
  have body_ := (Typing.reachable_typed typed done.active.position.reached).2.1
  exact (h.extend weak).resume typed concrete fetch prep found (returns_promised body_ exit_)
    (done.outcome typed valid arity exit_)
    (restore t weak ok slots ⟨pc,done.active,exit_⟩) (track ok slots ⟨pc,done.tracked,exit_⟩)

theorem Ancestry.foreign {ok : Bool} (h : @Ancestry r p root n policy q start pc s)
    (typed : WellTyped p root n) (dispatch : Dispatch p root n) (concrete : Instantiated p root n)
    (fetch : q.code[pc]? = some (.step (.call name ts xs ws) y z))
    (prep : prepareCall s xs ws = .ok (some (args,views))) (found : p.procs.find? (·.decl.name == name) = some target)
    (native : target.decl.nativeLeaf = some leaf) (promised : PromisedExit target.decl args ok slots)
    (output : @Outcome r p.records target.decl args ok slots) :
    @Ancestry r p root n policy q start (if ok then y else z) (restoreArgs (moveArgs s xs) xs (restoreParents views slots)) :=
  h.resume typed concrete fetch prep found (leaf_promised typed (List.mem_of_find?_eq_some found) native promised)
    output (h.active.foreign typed dispatch concrete fetch prep found native promised output.typed)
    ((tracking typed dispatch concrete).foreign h.tracked fetch prep found native ⟨promised,fun _ => output.kept⟩)

/-- A named live output exists and is a nonempty projection of one
    of its declared inputs as represented by the Reference machine. -/
theorem Outcome.ancestor {i : Nat} (h : Outcome rs d args ok slots) (formal : d.args[i]? = some dst)
    (kind : readType dst.ty) (named : dst.origins.isSome) (alive : d.liveOnExit ok dst) :
    ∃ value, slots[i]! = some value ∧ Projected (SuppliedBy d args dst) value := by
  obtain ⟨v,held,_⟩ := (h.typed i dst formal).get alive
  exact ⟨v,held,h.from_ formal kind named alive v held⟩

end Vive.Core.Reference.Typed.Loans
