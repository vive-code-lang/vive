-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.Owned.Exact.Paths.Source

/-!
# Physical paths between caller observations

The active worker retains its input vector and direct raw replies.
A completed invocation contributes its full tree. An unfinished
local call steps into its worker. Any silent steps leading to a
visible action preserve memory and provider state.
-/
namespace Vive.Compiler.Correspondence.Lexical.Owned.Exact.Paths
open Core Reference Marked

structure Location (σ : Type) extends Focus σ where
  proc : CheckedProc
  pc : Nat
  slots : Slots

def Location.start (name : String) (args : Slots) (m : Memory) (h : σ) (q : CheckedProc) : Location σ :=
  ⟨Focus.start name args m h,q,0,entrySlots q args⟩

def Location.initial (ctx : Session g σ) := start ctx.root ctx.args ctx.mem ctx.host ctx.proc

def Location.frame (l : Location σ) : Machine.Frame := ⟨l.proc,l.pc,l.slots⟩

def Location.advance (l : Location σ) (pc : Nat) (slots : Slots) := {l with pc,slots}

def Location.replied (l : Location σ) (pc : Nat) (slots : Slots) (r : Exchange) (m : Memory) (h : σ) :=
  {l with pc,slots,toFocus := l.toFocus.received r m h}

def Location.expose (l : Location σ) (p : Program) := {l.toFocus with prior := p.history l.prior}

def Event.visible (e : Event σ) (p : Program) : Bool :=
  match e with
  | .enter name _ => (p.definition name).isSome
  | .reply .. => true

def Event.expose (e : Event σ) (p : Program) : Event σ :=
  match e with
  | .enter n args => .enter n args
  | .reply r child m h =>
    let nested := if p.owned r.name then p.visibleTree child else .external
    .reply (project (responses p.contracts) r) nested m h

inductive Action (ctx : Session g σ) (a : Location σ) : Event σ → Location σ → Prop where
  | enter (fetch : a.proc.code[a.pc]? = some (.step (.call name ts args ws) y z))
      (prep : prepareCall a.slots args ws = .ok (some (xs,parents)))
      (found : Machine.findProc g name = .ok q) (local_ : q.decl.nativeLeaf.isSome = false) :
      Action ctx a (.enter name xs) (.start name xs a.mem a.host q)
  | reply (fetch : a.proc.code[a.pc]? = some (.step (.call name ts args ws) y z))
      (prep : prepareCall a.slots args ws = .ok (some (xs,parents)))
      (response : Response ctx name xs a.mem a.host bit raw n k body) :
      Action ctx a (.reply (answer name xs bit raw) body n k)
        (a.replied (if bit then y else z) (restoreArgs (moveArgs a.slots args) args (restoreParents parents raw))
          (answer name xs bit raw) n k)
  | op (fetch : a.proc.code[a.pc]? = some (.step op y z)) (ran : runOp ctx.policy a.slots a.mem op = .ok e)
      (event : effects a.proc op a.slots e = [r]) :
      Action ctx a (.reply r .external e.mem a.host)
        (a.replied (if e.ok then y else z) e.slots r e.mem a.host)

def Step (prog : Program) (ctx : Session g σ) (a : Location σ) (e : Event σ) (dest : Location σ) :=
  ∃ pc slots label, Approach ctx.policy a.proc a.mem pc slots a.pc a.slots ∧
    Action ctx (a.advance pc slots) label dest ∧ label.visible prog ∧ label.expose prog = e

def Present (prog : Program) (ctx : Session g σ) (a : Location σ) (point : Observation) :=
  ∃ pc slots, Approach ctx.policy a.proc a.mem pc slots a.pc a.slots ∧ Boundary prog a.name ctx a.proc pc slots a.mem point

def Seen (prog : Program) (ctx : Session g σ) (a : Location σ) (events : List (Event σ)) (end_ : Focus σ) (point : Observation) :=
  ∃ b, Walk (Step prog ctx) a events b ∧ b.expose prog = end_ ∧ Present prog ctx b point

@[simp] theorem Location.expose_start (p : Program) (h : σ) :
    (Location.start name args m h q).expose p = Focus.start name args m h := rfl

variable {pc : Nat} {slots : Slots}

@[simp] theorem Location.advance_slots (l : Location σ) : (l.advance pc slots).slots = slots := rfl
@[simp] theorem Location.advance_mem (l : Location σ) : (l.advance pc slots).mem = l.mem := rfl
@[simp] theorem Location.advance_host (l : Location σ) : (l.advance pc slots).host = l.host := rfl
@[simp] theorem Location.expose_mem (l : Location σ) : (l.expose p).mem = l.mem := rfl
@[simp] theorem Location.expose_host (l : Location σ) : (l.expose p).host = l.host := rfl

@[simp] theorem Location.expose_advance (l : Location σ) : (l.advance pc slots).expose p = l.expose p := rfl

@[simp] theorem Location.expose_reply (l : Location σ) :
    (l.replied pc slots r m h).expose p = (l.expose p).received (project (responses p.contracts) r) m h := by
  simp [expose,replied,Focus.received,Program.history]

@[simp] theorem Event.expose_call (p : Program) (tree : Tree σ) :
    (Event.reply (answer name xs bit raw) tree m h).expose p =
      .reply (answer name xs bit (p.publicSlots name raw)) (p.nested name tree) m h := rfl

@[simp] theorem Event.expose_plain (p : Program) (h : σ) :
    (Event.reply r .external m h).expose p = .reply (project (responses p.contracts) r) .external m h := by
  simp [expose,Program.visibleTree]

@[simp] theorem project_answer (p : Program) :
    project (responses p.contracts) (answer name xs b out) = answer name xs b (p.publicSlots name out) := rfl

end Vive.Compiler.Correspondence.Lexical.Owned.Exact.Paths
