-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Certification.Traversal
import Vive.Compiler.Correspondence.Recipes
import Vive.Compiler.Correspondence.Alignment
import Vive.Compiler.Correspondence.Run

/-! Independently check the composition of generated key workers. The
    input to the comparison is the instantiated nominal layout. -/
namespace Vive.Compiler.Correspondence.Traversal
open Core Reference Selection

local instance : BEq Keys.Kind := instBEqOfDecidableEq

inductive Command where
  | op (primitive : Op)
  | key (kind : Keys.Kind) (ty : Ty) (args : List Nat)
  | helper (name : String) (args : List Nat)

def Command.operation (k : Recipe) : Command → Op
  | .op primitive => primitive
  | .key kind ty args => .call (k.name kind ty) [] args []
  | .helper n args => .call (KeyLower.helperSymbol k.entry n) [] args []

def Command.known (k : Recipe) : Command → Prop
  | .op prim => (prim matches .call ..) = false
  | .key kind ty _ => (kind,ty) ∈ k.requests ∧ (k.library.findProc? (k.name kind ty)).isSome
  | .helper n _ => (k.library.findProc? (KeyLower.helperSymbol k.entry n)).isSome

instance : Decidable (Command.known k c) := by cases c <;> unfold Command.known <;> infer_instance

inductive Steps where
  | ret (ok : Bool)
  | next (cmd : Command) (tail : Steps)
  | branch (cmd : Command) (yes no : Steps)

def fields (kind : Keys.Kind) (r : Record) (ts : List Ty) : List (Field × Nat) :=
  let xs := (r.fieldsAt ts).zipIdx
  if kind = .compareRef ∧ r.hasOrderProjection then xs.filter (·.1.isOrderField) else xs

private def stop := Steps.ret true
private def endViews (views : List Nat) (rest : Steps) := Steps.next (.op (.endLoans views)) rest
private def same (i : Nat) := Command.op (.cmp .eq (.reg i) (.lit 1))
private def member (target source index : Nat) := Command.op (.borrow target source ⟨true,[index]⟩)

/-- Each record projection retains its original field index. A fold
    carries one accumulator. A comparison visits the next field only
    when the last comparison produced one. -/
def record (kind : Keys.Kind) (r : Record) (ts : List Ty) : Steps :=
  let xs := (fields kind r ts).zipIdx
  if kind = .foldRef then
    xs.foldr (fun ((f,index),i) rest =>
      let view := 2+i
      .next (member view 0 index) (.branch (.key kind f.ty [view,1])
        (endViews [view] rest) (endViews [view] stop))) stop
  else
    .next (.op (.set 2 (.lit 1))) (xs.foldr (fun ((f,index),i) rest =>
      let left := 3+2*i
      let right := left+1
      let finish := endViews [left,right]
      .next (member left 0 index) (.next (member right 1 index)
        (.branch (.key kind f.ty [left,right,2]) (finish (.branch (same 2) rest stop)) (finish stop)))) stop)

def pipeline (t : Ty) : Steps :=
  .next (.helper "hash_seed" [1])
    (.next (.key .foldRef t [0,1]) (.next (.helper "hash_finish" [1]) stop))

private def borrow (target source : Nat) := Command.op (.borrow target source ⟨false,[]⟩)

private def owned (kind : Keys.Kind) (ty : Ty) (views args : List Nat) (ok : Steps) :=
  Steps.branch (.key kind ty args) (endViews views ok) (endViews views (.ret false))

private def wordRelation (comparing : Bool) : Steps :=
  let read := fun i parent => Command.op (.scalar i (.project parent ⟨true,[]⟩))
  let finish := if comparing then Op.bin .order 2 (.reg 3) (.reg 4)
    else .select .eq 2 (.reg 3) (.reg 4) (.lit 1) (.lit 0)
  .next (read 3 0) (.next (read 4 1) (.next (.op finish) stop))

/-- An integer contributes one word before the finalizer. -/
def integerHash (r : IntRep) (word : Bool) : List Op :=
  let shift := fun n => [Op.bin .shr 2 (.reg 1) (.lit n),Op.bin .xor 1 (.reg 1) (.reg 2)]
  let mul := fun n => [Op.bin .mul 1 (.reg 1) (.lit n)]
  let (load,i) := if word then ([],0) else ([Op.scalar 2 (.integer ⟨.bits,r,.word⟩ (.reg 0) (.lit 0))],2)
  load ++ [.bin .xor 1 (.lit 14695981039346656037) (.reg i)] ++
    mul 1099511628211 ++ shift 30 ++ mul 13787848793156543929 ++ shift 27 ++ mul 10723151780598845931 ++ shift 31

/-- Typed predicates on owned or projected scalar operands. -/
def integerRelation (r : IntRep) (borrowed comparing : Bool) : List Op :=
  let first := if borrowed then (if comparing then 5 else 4) else 0
  let load (i : Nat) : Op := .scalar (first+i) (.project i ⟨true,[]⟩)
  let test (cmp : IntFn) (dst : Nat) : List Op :=
    [.scalar 3 (.integer ⟨cmp,r,.word⟩ (.reg (first+1)) (.reg first)),.scalar dst (.wordOfBool 3)]
  (if borrowed then [load 0,load 1] else []) ++
    if comparing then test .le 2 ++ test .lt 4 ++ [.bin .add 2 (.reg 4) (.reg 2)] else test .eq 2

/-- A leaf without a composition uses its separately checked library
    body. Record traversal and owning-to-borrowed calls have an
    independent control and operand specification. -/
def describe (records : List Record) (kind : Keys.Kind) (t : Ty) : Option Steps :=
  match kind with
  | .hash => some <| match t.intDomain? with
    | some d => (integerHash d.rep (t == .word)).foldr (fun op => .next (.op op)) stop
    | none => .next (borrow 2 0) (owned .hashRef t [2] [2,1] stop)
  | .compare | .equal =>
    let comparing := kind == .compare
    let scalar := fun r => (integerRelation r false comparing).foldr (fun op => .next (.op op))
      (if comparing then stop else .branch (same 2) stop (.ret false))
    some <| match t.intDomain? with
    | some d => scalar d.rep
    | none =>
      if comparing then .next (borrow 3 0) (.next (borrow 4 1) (owned .compareRef t [3,4] [3,4,2] stop))
      else .next (borrow 2 0) (.next (borrow 3 1) (.next (.op (.set 4 (.lit 1)))
        (owned .equalRef t [2,3] [2,3,4] (.branch (same 4) stop (.ret false)))))
  | .hashRef => some (pipeline t)
  | _ => match t with
    | .word => if kind = .foldRef then none else some (wordRelation (kind == .compareRef))
    | .named name ts => (records.find? (·.name == name)).map (record kind · ts)
    | _ => none

inductive Matches (p : Checked) (k : Recipe) (q : CheckedProc) : Steps → Nat → Prop where
  | ret (site : q.code[pc]? = some (.ret ok)) : Matches p k q (.ret ok) pc
  | next (known : cmd.known k) (site : q.code[pc]? = some (.step (cmd.operation k) y y))
      (tail : Matches p k q rest y) : Matches p k q (.next cmd rest) pc
  | branch (known : cmd.known k) (site : q.code[pc]? = some (.step (cmd.operation k) y z))
      (left : Matches p k q yes y) (right : Alignment.refusal p p (cmd.operation k) → Matches p k q no z) :
      Matches p k q (.branch cmd yes no) pc

private def verify (p : Checked) (k : Recipe) (q : CheckedProc) (pc : Nat) :
    (steps : Steps) → Option (PLift (Matches p k q steps pc))
  | .ret ok =>
    if h : q.code[pc]? = some (.ret ok) then some ⟨.ret h⟩ else none
  | .next cmd rest =>
    match site : q.code[pc]? with
    | some (.step op y z) =>
      if h : cmd.known k ∧ op = cmd.operation k ∧ z = y then
        (verify p k q y rest).map fun m => ⟨.next h.1 (by rwa [h.2.1,h.2.2] at site) m.down⟩
      else none
    | _ => none
  | .branch cmd yes no =>
    match site : q.code[pc]? with
    | some (.step op y z) =>
      if h : cmd.known k ∧ op = cmd.operation k then do
        let left ← verify p k q y yes
        have inst := h.2 ▸ site
        if can : Alignment.refusal p p (cmd.operation k) then
          let right ← verify p k q z no
          return ⟨.branch h.1 inst left.down (fun _ => right.down)⟩
        else return ⟨.branch h.1 inst left.down (fun bad => (can bad).elim)⟩
      else none
    | _ => none

def CheckedKey (records : List Record) (graph : Checked) (k : Recipe) (use : Keys.Kind × Ty) :=
  ∀ q script, graph.findProc? (k.name use.1 use.2) = some q → describe records use.1 use.2 = some script →
    Matches graph k q script 0

private def checkKey (records : List Record) (graph : Checked) (k : Recipe) (kind : Keys.Kind) (t : Ty) :
    Result (PLift (CheckedKey records graph k (kind,t))) :=
  match found : graph.findProc? (k.name kind t), meaning : describe records kind t with
  | some q,some script =>
    match verify graph k q 0 script with
    | none => throw s!"{q.decl.name}: structural key order differs from '{t.spelling}'"
    | some valid => pure ⟨by
      intro _ _ hit desc
      cases Option.some.inj (hit.symm.trans found)
      cases Option.some.inj (desc.symm.trans meaning)
      exact valid.down⟩
  | none,_ => pure ⟨fun _ _ hit _ => by cases found.symm.trans hit⟩
  | _,none => pure ⟨fun _ _ _ desc => by cases meaning.symm.trans desc⟩

def check (records : List Record) (graph : Checked) (k : Recipe) :
    (uses : Requests) → Result (PLift (∀ use ∈ uses, CheckedKey records graph k use)) :=
  Certification.all fun (kind,t) => checkKey records graph k kind t

theorem field_order (kind : Keys.Kind) (r : Record) (ts : List Ty) :
    (fields kind r ts).map Prod.fst = if kind = .compareRef then r.orderFieldsAt ts else r.fieldsAt ts := by
  have select (xs : List Field) (n : Nat) :
      ((xs.zipIdx n).filter (·.1.isOrderField)).map Prod.fst = xs.filter (·.isOrderField) := by
    induction xs generalizing n with
    | nil => rfl
    | cons f fs ih => cases mark : f.isOrderField <;> simp [List.zipIdx_cons,mark,ih]
  simp only [fields,Record.orderFieldsAt]
  by_cases ordered : kind = .compareRef <;> by_cases project : r.hasOrderProjection
  all_goals simp [ordered,project,select]

/-- Evaluate the memory effects of the syntax with the real Reference
    operator and call tree. No program counters occur in the recipe. -/
inductive Observed (p : Checked) (policy : RunPolicy) : Op → Slots → Memory → Bool → Slots → Memory → Prop where
  | op (ran : runOp policy s m op = .ok e) : Observed p policy op s m e.ok e.slots e.mem
  | call (target : Machine.findProc p name = .ok q) (local_ : q.decl.nativeLeaf.isNone = true)
      (body : Run p policy q 0 (entrySlots q (gatherArgs s args)) m ok returned after) :
      Observed p policy (.call name [] args []) s m ok (restoreArgs (moveArgs s args) args returned) after

inductive Evaluates (p : Checked) (k : Recipe) (policy : RunPolicy) :
    Steps → Slots → Memory → Bool → Slots → Memory → Prop where
  | ret : Evaluates p k policy (.ret ok) s m ok s m
  | next (known : cmd.known k) (ran : Observed p policy (cmd.operation k) s m status t after)
      (tail : Evaluates p k policy next t after ok u final) :
      Evaluates p k policy (.next cmd next) s m ok u final
  | branch (known : cmd.known k) (ran : Observed p policy (cmd.operation k) s m status t after)
      (tail : Evaluates p k policy (if status then yes else no) t after ok u final) :
      Evaluates p k policy (.branch cmd yes no) s m ok u final

private theorem exitPC (ran : Run p policy q pc s m ok t after) :
    ∃ i : Nat, q.code[i]? = some (.ret ok) := by
  induction ran with
  | returned site => exact ⟨_,site⟩
  | jump | op | refused | call => assumption

private theorem Observed.refused {op : Op} (ran : Observed p policy op s m ok next after) (fail : ok = false) :
    Alignment.refusal p p op := by
  cases ran with
  | op ran => exact Alignment.refused ran fail
  | call found _ body =>
    obtain ⟨_,exit_⟩ := exitPC body
    rw [fail] at exit_
    apply Alignment.localRefusal _ exit_
    unfold Machine.findProc at found
    split at found <;> cases found
    assumption

private theorem Command.whole {cmd : Command} (ok : cmd.known k)
    (call : cmd.operation k = .call name ts args ws) : ts = [] ∧ ws = [] := by
  cases cmd <;> cases call
  · cases ok
  · exact ⟨rfl,rfl⟩
  · exact ⟨rfl,rfl⟩

private theorem Matches.whole (h : Matches p k q script pc)
    (site : q.code[pc]? = some (.step (.call n ts args ws) y z)) : ts = [] ∧ ws = [] := by
  cases h with
  | ret exit_ => rw [exit_] at site; cases site
  | next ok hit _ | branch ok hit _ _ =>
    exact Command.whole ok (IR.Instruction.step.inj (Option.some.inj (hit.symm.trans site))).1

private theorem Matches.advance (h : Matches p k q script pc) (site : q.code[pc]? = some (.step op y z))
    (ran : Observed p policy op s m status t after)
    (continue_ : ∀ rest, Matches p k q rest (if status then y else z) →
      Evaluates p k policy rest t after result slots final) :
    Evaluates p k policy script s m result slots final := by
  cases h with
  | ret exit_ => rw [exit_] at site; cases site
  | next ok hit tail =>
    cases Option.some.inj (hit.symm.trans site)
    exact .next ok ran (continue_ _ (by simpa only [ite_self] using tail))
  | branch valid hit yes no =>
    cases Option.some.inj (hit.symm.trans site)
    apply Evaluates.branch valid ran
    cases status
    · exact continue_ _ (no (ran.refused rfl))
    · exact continue_ _ yes

theorem Matches.result (h : Matches p k q script pc) (actual : Run p policy q pc s m ok t final) :
    Evaluates p k policy script s m ok t final := by
  induction actual generalizing script with
  | returned site =>
    cases h with
    | ret hit => cases Option.some.inj (hit.symm.trans site); exact .ret
    | next _ hit _ | branch _ hit _ _ => rw [hit] at site; cases site
  | jump site _ _ =>
    cases h with
    | ret hit | next _ hit _ | branch _ hit _ _ => rw [hit] at site; cases site
  | op site ran _ ih => exact h.advance site (.op ran) (@ih)
  | refused site pre _ _ =>
    obtain ⟨_,rfl⟩ := h.whole site
    rw [prepare_empty] at pre; cases pre
  | call site pre target ordinary body tail _ ih =>
    obtain ⟨rfl,rfl⟩ := h.whole site
    rw [prepare_empty] at pre
    cases pre
    exact h.advance site (.call target ordinary body) (@ih)

theorem Matches.execution (fit : Matches p k q script 0)
    (ran : Machine.exec p policy fuel (Machine.frame q args) [] m = .ok (.returned ok returned,after)) :
    Evaluates p k policy script (entrySlots q args) m ok returned after :=
  fit.result (Run.of_exec ran)

private theorem Observed.extend {operation : Op} (ran : Observed p policy operation s m status t after)
    {pc : Nat} (site : q.code[pc]? = some (.step operation y z))
    (tail : Run p policy q (if status then y else z) t after ok returned final) :
    Run p policy q pc s m ok returned final := by
  cases ran with
  | op step => exact .op site step tail
  | call target local_ body =>
    apply Run.call site (parents := []) _ target local_ body tail
    rw [prepare_empty]

theorem Matches.run (fit : Matches p k q script pc) (evaluated : Evaluates p k policy script s m ok t after) :
    Run p policy q pc s m ok t after := by
  induction evaluated generalizing pc with
  | ret => cases fit; exact .returned (by assumption)
  | next _ op _ ih =>
    cases fit with
    | next _ site next => exact op.extend site (by simpa only [ite_self] using ih next)
  | @branch _ _ result _ _ _ _ _ _ _ _ _ ran _ ih =>
    cases fit with
    | branch _ site y z =>
      apply ran.extend site
      cases result
      · exact ih (z (ran.refused rfl))
      · exact ih y

end Vive.Compiler.Correspondence.Traversal
