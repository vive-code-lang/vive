-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Provider.Execution

/-!
# Calls and nominal releases observed by one invocation

For a marked owner the relevant identity is the value returned by its
acquisition, and the consuming operation receives it as a call argument.
`History` records the direct calls of an invocation, whether answered by
a Core procedure or a native leaf, and the releases of nominal
values and their temporary references. The prepared arguments include any
child windows. The history threads the actual memory and provider states
through each child. A failed window preflight never calls the worker.
-/

namespace Vive.Compiler.Correspondence.Marked
open Core Reference Reference.Machine

inductive Target where
  | procedure (name : String)
  | release
  | item (index : UInt64)
  | textEq
  deriving DecidableEq, Repr

instance : Coe String Target := ⟨Target.procedure⟩
instance : ToString Target := ⟨fun t => match t with
  | .procedure n => n
  | .release => "release of a nominal place"
  | .item i => s!"exchange item {i}"
  | .textEq => "host text comparison"⟩

structure Exchange where
  name : Target
  args : Slots
  ok : Bool
  returned : Slots

/-- Observe each drop of a named carrier or a borrowed reference.
This includes resident iterators, direct element references and the
parent adapter retained for the duration of such a loan. -/
def releaseAt (q : CheckedProc) : Op → Option Nat
  | .drop i => match (q.decl.slots[i]?).map (fun (s : Slot) => s.ty) with
    | some (.named ..) | some (.buf _) | some (.ref _) => some i
    | _ => none
  | _ => none

theorem releaseAt_drop (found : releaseAt q op = some i) : op = .drop i := by
  cases op <;> try contradiction
  simp only [releaseAt] at found
  split at found <;> cases found <;> rfl

def Exchange.release (v : Option Value) : Exchange := ⟨.release, #[v], true, #[]⟩

def releases (q : CheckedProc) (op : Op) (s : Slots) :=
  ((releaseAt q op).map fun i => Exchange.release s[i]!).toList

/-- Observe the two operands of a literal indexed exchange, before
the primitive and on its actual result. -/
def Exchange.item (i : UInt64) (buf elem : Nat) (before : Slots) (after_ : Effect) : Exchange :=
  ⟨.item i, #[before[buf]!,before[elem]!],after_.ok,#[after_.slots[buf]!,after_.slots[elem]!]⟩

def items (s : Slots) (out : Effect) : Op → List Exchange
  | .exchange buf (.lit i) elem => [.item i buf elem s out]
  | _ => []

def Exchange.textEq (left right : Option Value) (equal : Bool) : Exchange :=
  ⟨.textEq,#[left,right],equal,#[]⟩

def interactions (s : Slots) (out : Effect) : Op → List Exchange
  | .host (.textEq a b) => [Exchange.textEq s[a]! s[b]! out.ok]
  | other => items s out other

theorem interaction_kind (member : r ∈ interactions s out op) : r.name = .textEq ∨ r ∈ items s out op := by
  unfold interactions at member
  split at member
  · cases List.mem_singleton.mp member
    exact .inl rfl
  · exact .inr member

def effects (q : CheckedProc) (op : Op) (s : Slots) (out : Effect) := releases q op s ++ interactions s out op

/-- A recorded release is the machine's actual release of the live value. -/
theorem release_effect (mark : releaseAt q op = some slot) (ran : runOp policy s m op = .ok out) :
    ∃ v, releases q op s = [Exchange.release (some v)] ∧ liveAt s slot = .ok v ∧
      out.slots = s.set! slot none ∧ out.mem = Reference.release v m := by
  have eq := releaseAt_drop mark
  subst op
  obtain ⟨v,live,done⟩ := Result.bind_ok ran
  cases done
  refine ⟨v,?_,live,rfl,rfl⟩
  have actual : s[slot]! = some v := by
    unfold liveAt at live
    split at live <;> cases live
    rename_i hit
    simp only [Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?]
    cases get : s[slot]? <;> simp [get] at hit ⊢
    exact hit
  simp [releases,mark,actual]

/-- Observe either a return or a prepared call before its reply. -/
inductive Observation where
  | returned (ok : Bool) (slots : Slots)
  | request (name : Target) (args : Slots)

inductive Observes (p : Checked) (policy : RunPolicy) (oracle : Provider.Oracle σ) :
    CheckedProc → Nat → Slots → Memory → σ → List Exchange → Observation → Memory → σ → Prop where
  | item (fetch : q.code[pc]? = some (.step (.exchange buf (.lit i) elem) yes no)) :
      Observes p policy oracle q pc s m h [] (.request (.item i) #[s[buf]!,s[elem]!]) m h
  | text (fetch : q.code[pc]? = some (.step (.host (.textEq x y)) yes no)) :
      Observes p policy oracle q pc s m h [] (.request .textEq #[s[x]!,s[y]!]) m h
  | request (fetch : q.code[pc]? = some (.step (.call name types args ws) yes no))
      (pre : prepareCall s args ws = .ok (some (actual, parents))) :
      Observes p policy oracle q pc s m h [] (.request (.procedure name) actual) m h
  | release (fetch : q.code[pc]? = some (.step op y n)) (mark : releaseAt q op = some i)
      (live : liveAt s i = .ok v) :
      Observes p policy oracle q pc s m h [] (.request .release #[s[i]!]) m h
  | ret (fetch : q.code[pc]? = some (.ret ok)) :
      Observes p policy oracle q pc s m h [] (.returned ok s) m h
  | jump (fetch : q.code[pc]? = some (.jump dst))
      (tail : Observes p policy oracle q dst s m h trace point n k) :
      Observes p policy oracle q pc s m h trace point n k
  | op (fetch : q.code[pc]? = some (.step op yes no))
      (ran : runOp policy s m op = .ok out)
      (tail : Observes p policy oracle q (if out.ok then yes else no) out.slots out.mem h trace point n k) :
      Observes p policy oracle q pc s m h (effects q op s out ++ trace) point n k
  | denied (fetch : q.code[pc]? = some (.step (.call name types args ws) yes no))
      (pre : prepareCall s args ws = .ok none)
      (tail : Observes p policy oracle q no s m h trace point n k) :
      Observes p policy oracle q pc s m h trace point n k
  | call (fetch : q.code[pc]? = some (.step (.call name types args ws) yes no))
      (pre : prepareCall s args ws = .ok (some (actual, parents)))
      (target : findProc p name = .ok child) (local_ : child.decl.nativeLeaf.isSome = false)
      (body : Observes p policy oracle child 0 (entrySlots child actual) m h nested (.returned answer returned) after mid)
      (tail : Observes p policy oracle q (if answer then yes else no)
        (restoreArgs (moveArgs s args) args (restoreParents parents returned)) after mid trace point n k) :
      Observes p policy oracle q pc s m h (⟨.procedure name, actual, answer, returned⟩ :: trace) point n k
  | native (fetch : q.code[pc]? = some (.step (.call name types args ws) yes no))
      (pre : prepareCall s args ws = .ok (some (actual, parents)))
      (target : findProc p name = .ok child) (leaf : child.decl.nativeLeaf = some provider)
      (reply : oracle provider actual m h out mid)
      (tail : Observes p policy oracle q (if out.ok then yes else no)
        (restoreArgs (moveArgs s args) args (restoreParents parents out.slots)) out.mem mid trace point n k) :
      Observes p policy oracle q pc s m h (⟨.procedure name, actual, out.ok, out.slots⟩ :: trace) point n k

/-- The number of local frame transitions before an observation. A
completed child invocation contributes one caller transition. This
index supports induction through even a silent lexical backedge. -/
inductive Depth {p : Checked} {policy : RunPolicy} {oracle : Provider.Oracle σ} :
    {q : CheckedProc} → {pc : Nat} → {s : Slots} → {m : Memory} → {h : σ} → {trace : List Exchange} →
    {point : Observation} → {n : Memory} → {k : σ} → Observes p policy oracle q pc s m h trace point n k → Nat → Prop where
  | item : Depth (.item site) 0
  | text : Depth (.text site) 0
  | request : Depth (.request site pre) 0
  | release : Depth (.release site mark live) 0
  | ret : Depth (.ret site) 0
  | jump (later : Depth tail d) : Depth (.jump site tail) (d+1)
  | op (later : Depth tail d) : Depth (.op site ran tail) (d+1)
  | denied (later : Depth tail d) : Depth (.denied site no tail) (d+1)
  | call (later : Depth tail d) : Depth (.call site pre target local_ body tail) (d+1)
  | native (later : Depth tail d) : Depth (.native site pre target leaf reply tail) (d+1)

theorem Observes.sized (run : Observes p policy oracle q pc s m h trace point n k) : ∃ d, Depth run d := by
  induction run with
  | item site => exact ⟨_,.item (site := site)⟩
  | text site => exact ⟨_,.text (site := site)⟩
  | request site pre =>
    exact ⟨_,.request (site := site) (pre := pre)⟩
  | release site mark live =>
    exact ⟨_,.release (site := site) (mark := mark) (live := live)⟩
  | ret site =>
    exact ⟨_,.ret (site := site)⟩
  | jump site _ ih =>
    obtain ⟨_,h⟩ := ih
    exact ⟨_,.jump (site := site) h⟩
  | op site ran _ ih =>
    obtain ⟨_,h⟩ := ih
    exact ⟨_,.op (site := site) (ran := ran) h⟩
  | denied site no _ ih =>
    obtain ⟨_,h⟩ := ih
    exact ⟨_,.denied (site := site) (no := no) h⟩
  | call site pre target local_ body _ _ ih =>
    obtain ⟨_,h⟩ := ih
    exact ⟨_,.call (site := site) (pre := pre) (target := target) (local_ := local_) (body := body) h⟩
  | native site pre target leaf reply _ ih =>
    obtain ⟨_,h⟩ := ih
    exact ⟨_,.native (site := site) (pre := pre) (target := target) (leaf := leaf) (reply := reply) h⟩

/-- A complete invocation, observed at its ordinary return. -/
abbrev History (p : Checked) (policy : RunPolicy) (oracle : Provider.Oracle σ)
    (q : CheckedProc) (pc : Nat) (slots : Slots) (m : Memory) (h : σ)
    (trace : List Exchange) (ok : Bool) (out : Slots) (mem : Memory) (state : σ) :=
  Observes p policy oracle q pc slots m h trace (.returned ok out) mem state

def History.resumeFrame (c : Continuation) (ok : Bool) (s : Slots) : Frame :=
  { c.caller with
    pc := if ok then c.yes else c.no
    slots := restoreArgs c.caller.slots c.args (restoreParents c.parents s) }

private inductive Returns (p : Checked) (policy : RunPolicy) (oracle : Provider.Oracle σ) :
    List Continuation → Bool → Slots → Memory → σ → Bool → Slots → Memory → σ → Prop where
  | nil : Returns p policy oracle [] ok s m h ok s m h
  | cons (tail : History p policy oracle c.caller.proc (History.resumeFrame c ok s).pc (History.resumeFrame c ok s).slots m h trace a v x j)
      (rest : Returns p policy oracle cs a v x j done r n k) :
      Returns p policy oracle (c :: cs) ok s m h done r n k

private def Split (p : Checked) (policy : RunPolicy) (oracle : Provider.Oracle σ)
    (f : Frame) (stack : List Continuation) (m : Memory) (h : σ)
    (ok : Bool) (r : Slots) (n : Memory) (k : σ) :=
  ∃ trace a v x j, History p policy oracle f.proc f.pc f.slots m h trace a v x j ∧
    Returns p policy oracle stack a v x j ok r n k

private def Continues (p : Checked) (policy : RunPolicy) (oracle : Provider.Oracle σ)
    (next : Next) (mid : σ) (ok : Bool) (r : Slots) (n : Memory) (k : σ) :=
  match next with
  | .next f stack m => Split p policy oracle f stack m mid ok r n k
  | .stop result m => result = Stop.returned ok r ∧ m = n ∧ mid = k

private theorem splitStep (first : Provider.Step p policy oracle f stack m h next mid)
    (after : Continues p policy oracle next mid ok r n k) : Split p policy oracle f stack m h ok r n k := by
  cases first with
  | foreign foreign =>
    cases foreign with
    | dispatch fetch pre target leaf reply =>
      obtain ⟨_, _, _, _, _, tail, rest⟩ := after
      exact ⟨_, _, _, _, _, .native fetch pre target leaf reply tail, rest⟩
  | ordinary step =>
    cases InstructionStep.observed step with
    | fault => cases after.1
    | ret fetch =>
      cases stack with
      | nil =>
        obtain ⟨same, rfl, rfl⟩ := after
        cases same
        exact ⟨_, _, _, _, _, .ret fetch, .nil⟩
      | cons _ _ =>
        obtain ⟨_, _, _, _, _, tail, rest⟩ := after
        exact ⟨_, _, _, _, _, .ret fetch, .cons tail rest⟩
    | jump fetch =>
      obtain ⟨_, _, _, _, _, tail, rest⟩ := after
      exact ⟨_, _, _, _, _, .jump fetch tail, rest⟩
    | op fetch raw =>
      obtain ⟨_, _, _, _, _, tail, rest⟩ := after
      exact ⟨_, _, _, _, _, .op fetch raw tail, rest⟩
    | refused fetch pre =>
      obtain ⟨_, _, _, _, _, tail, rest⟩ := after
      exact ⟨_, _, _, _, _, .denied fetch pre tail, rest⟩
    | call fetch pre target local_ =>
      obtain ⟨_, _, _, _, _, child, rest⟩ := after
      cases rest with
      | cons tail rest =>
        exact ⟨_, _, _, _, _, .call fetch pre (by simp [findProc, Checked.findProc?_eq, target])
          local_ child tail, rest⟩

private theorem splitExecution (ran : Provider.Execution p policy oracle f stack m h stop n k)
    (returns : stop = .returned ok r) : Split p policy oracle f stack m h ok r n k := by
  induction ran with
  | stop last => exact splitStep last ⟨returns, rfl, rfl⟩
  | next first _ ih => exact splitStep first (ih returns)

/-- Every ordinary execution has a direct call history with the same exit,
output slots, memory and provider state. -/
theorem History.ofExecution (ran : Provider.Execution p policy oracle f [] m h (.returned ok r) n k) :
    ∃ trace, History p policy oracle f.proc f.pc f.slots m h trace ok r n k := by
  obtain ⟨trace, _, _, _, _, body, rest⟩ := splitExecution ran rfl
  cases rest
  exact ⟨trace, body⟩

private def Follows (p : Checked) (policy : RunPolicy) (oracle : Provider.Oracle σ)
    (stack : List Continuation) (ok : Bool) (r : Slots) (n : Memory) (k : σ)
    (stop : Stop) (final : Memory) (state : σ) : Prop :=
  match stack with
  | [] => stop = Stop.returned ok r ∧ n = final ∧ k = state
  | c :: cs => Provider.Execution p policy oracle (History.resumeFrame c ok r) cs n k stop final state

theorem stepOp (fetch : q.code[pc]? = some (.step op yes no))
    (ran : runOp policy s m op = .ok out) :
    advance p policy ⟨q, pc, s⟩ stack m =
      .ok (.next ⟨q, if out.ok then yes else no, out.slots⟩ stack out.mem) := by
  cases op <;> first
    | solve | simp [advance, fetch, ran, bind, Except.bind, pure, Except.pure]
    | simp [runOp, throw] at ran

theorem stepCall (fetch : q.code[pc]? = some (.step (.call name types args ws) yes no))
    (pre : prepareCall s args ws = .ok (some (actual, parents)))
    (target : findProc p name = .ok child) (local_ : child.decl.nativeLeaf.isSome = false) :
    advance p policy ⟨q, pc, s⟩ stack m = .ok (.next (frame child actual)
      (⟨⟨q, pc, moveArgs s args⟩, args, parents, yes, no⟩ :: stack) m) := by
  simp [advance, fetch, pre, target, local_, bind, Except.bind, pure, Except.pure]

private theorem joinHistory (body : Observes p policy oracle q pc s m h trace point n k)
    (complete : point = .returned ok r) (after : Follows p policy oracle stack ok r n k stop final state) :
    Provider.Execution p policy oracle ⟨q, pc, s⟩ stack m h stop final state := by
  induction body generalizing stack ok r with
  | request | release | text | item => contradiction
  | ret fetch =>
    cases complete
    cases stack with
    | nil =>
      obtain ⟨rfl, rfl, rfl⟩ := after
      exact .stop (.ordinary (by simp [advance, fetch, pure, Except.pure]))
    | cons _ _ =>
      exact .next (.ordinary (by simp [advance, fetch, History.resumeFrame, pure, Except.pure])) after
  | jump fetch _ ih =>
    exact .next (.ordinary (by simp [advance, fetch, pure, Except.pure])) (ih complete after)
  | op fetch ran _ ih =>
    exact .next (.ordinary (stepOp fetch ran)) (ih complete after)
  | denied fetch pre _ ih =>
    exact .next (.ordinary (by simp [advance, fetch, pre, bind, Except.bind, pure, Except.pure])) (ih complete after)
  | native fetch pre target leaf reply _ ih =>
    exact .next (.foreign (.dispatch fetch pre target leaf reply)) (ih complete after)
  | call fetch pre target local_ _ _ child tail =>
    exact .next (.ordinary (stepCall fetch pre target local_)) (child rfl (tail complete after))

theorem History.execution (body : History p policy oracle q pc s m h trace ok r n k) :
    Provider.Execution p policy oracle ⟨q, pc, s⟩ [] m h (.returned ok r) n k :=
  joinHistory body rfl ⟨rfl, rfl, rfl⟩

/-- Erasing the exchanges gives exactly the ordinary returns of the
provider-extended Reference machine, including its final memory and host state. -/
theorem history_iff :
    (∃ trace, History p policy oracle q 0 (entrySlots q args) m h trace ok r n k) ↔
      Provider.Execution p policy oracle (frame q args) [] m h (.returned ok r) n k := by
  constructor
  · rintro ⟨_, body⟩
    exact body.execution
  · exact History.ofExecution

end Vive.Compiler.Correspondence.Marked
