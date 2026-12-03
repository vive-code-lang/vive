-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Surface.Frontend

/-! S-EXPR-001. Interpret a resolved Boolean expression directly from its
    syntax. The observable trace lists exactly the predicates evaluated,
    with operands identified by parameter position or literal value.
    A separate reader checks the chosen Core worker, including its entry
    copies, branches, materialization and exits. -/

namespace ViveProofs.Expressions.Boolean
open Vive.Core Vive.Core.IR Vive.Core.Reference
open Vive.Compiler.Correspondence.Expression (Source)
open Vive.Surface (Expr)

abbrev Inputs := Nat → UInt64

def operand (input : Inputs) : Arg → UInt64
  | .reg i => input i
  | .lit w => w

structure Test where
  relation : WordRelation
  lhs : Arg
  rhs : Arg
  deriving DecidableEq

local instance (r : WordRelation) (a b : Nat) : Decidable (r.holds a b) := by
  cases r <;> unfold WordRelation.holds <;> infer_instance

def Test.truth (t : Test) (input : Inputs) :=
  decide (t.relation.holds (operand input t.lhs).toNat (operand input t.rhs).toNat)

abbrev Trace := List (Test × Bool)

inductive Formula where
  | atom (predicate : Test)
  | negate (arg : Formula)
  | both (lhs rhs : Formula)
  | either (lhs rhs : Formula)

/-- The right subtree is inspected precisely when its value can affect
    the answer. This definition mentions neither labels nor instructions. -/
def Formula.eval (input : Inputs) : Formula → Bool × Trace
  | .atom t => (t.truth input, [(t,t.truth input)])
  | .negate a => let (v,l) := a.eval input; (!v,l)
  | .both a b =>
    let (v,l) := a.eval input
    if v then let (w,r) := b.eval input; (w,l++r) else (false,l)
  | .either a b =>
    let (v,l) := a.eval input
    if v then (true,l) else let (w,r) := b.eval input; (w,l++r)

private def relation : String → Option WordRelation
  | "==" => some .equal | "!=" => some .different
  | "<" => some .less | "<=" => some .atMost
  | ">" => some .greater | ">=" => some .atLeast
  | _ => none

private def readOperand (params : List String) : Expr → Option Arg
  | .name t => (params.idxOf? t.text).map .reg
  | .literal _ n => if n < 2^64 then some (.lit n.toUInt64) else none
  | .boolean _ b => some (.lit (if b then 1 else 0))
  | _ => none

def Formula.read (params : List String) : Expr → Option Formula
  | .unary op a => if op.text == "!" then (read params a).map .negate else none
  | .binary op a b => do
    if op.text == "&&" then return .both (← read params a) (← read params b)
    if op.text == "||" then return .either (← read params a) (← read params b)
    return .atom ⟨← relation op.text, ← readOperand params a, ← readOperand params b⟩
  | a => do return .atom ⟨.equal, ← readOperand params a, .lit 1⟩

/-- The specification includes ingress guards and ordinary refusal.
    Each successful arm returns a parameter or literal. -/
inductive Body where
  | exit (value : Option Arg)
  | branch (condition : Formula) (yes no : Body)

def Body.eval (b : Body) (input : Inputs) : Option UInt64 × Trace :=
  match b with
  | .exit v => (v.map (operand input),[])
  | .branch cond y n =>
    let (v,l) := cond.eval input
    let (w,r) := if v then y.eval input else n.eval input
    (w,l ++ r)

private def bounds (s : Source) (ty : Vive.Surface.Ty) : Option (UInt64 × UInt64) := do
  if ty == .named "Bool" then return (0,1)
  let d ← s.types.domain ty
  guard (0 ≤ d.lower && d.lower ≤ d.upper && d.upper < 2^64)
  return (d.lower.toNat.toUInt64,d.upper.toNat.toUInt64)

private def Body.ingress (s : Source) (body : Body) : Option Body :=
  let check := fun t b => Body.branch (.atom t) b (.exit none)
  s.fn.params.toList.zipIdx.foldrM (fun ((_,ty),i) b => do
    let (lo,hi) ← bounds s ty
    let b := if hi.toNat == 2^64-1 then b else check ⟨.atMost,.reg i,.lit hi⟩ b
    return if lo == 0 then b else check ⟨.atLeast,.reg i,.lit lo⟩ b) body

private def exitValue (params : List String) : List Vive.Surface.Stmt → Option Body
  | [.ret _ (some e)] => do return .exit (some (← readOperand params e))
  | [.ret _ none] => some (.exit none)
  | _ => none

/-- Inspect retained brace syntax and parameter order without using the
    lowering plan, inferred bounds or recorded branch destinations. -/
def Body.read (s : Source) : Option Body := do
  guard (bounds s s.fn.result).isSome
  let params := s.fn.params.toList.map (·.1)
  let .function {body := .statements seq,..} := s.fn.decl.value | none
  let body ← match seq.toList with
    | [.ret _ (some e)] => do
      guard (s.fn.result == .named "Bool")
      pure (Body.branch (← Formula.read params e) (.exit (some (.lit 1))) (.exit (some (.lit 0))))
    | .branch e y n :: tail => do
      pure (Body.branch (← Formula.read params e) (← exitValue params y.toList) (← exitValue params (n.toList ++ tail)))
    | _ => none
  body.ingress s

private theorem Body.negate (a : Formula) (input : Inputs) (y n : Body) :
    (Body.branch (.negate a) y n).eval input = (Body.branch a n y).eval input := by
  by_cases av : (a.eval input).1 = true <;> simp [Body.eval,Formula.eval,av]

private theorem Body.both (a b : Formula) (input : Inputs) (y n : Body) :
    (Body.branch (.both a b) y n).eval input = (Body.branch a (.branch b y n) n).eval input := by
  by_cases av : (a.eval input).1 = true <;> simp [Body.eval,Formula.eval,av,List.append_assoc]

private theorem Body.either (a b : Formula) (input : Inputs) (y n : Body) :
    (Body.branch (.either a b) y n).eval input = (Body.branch a y (.branch b y n)).eval input := by
  by_cases av : (a.eval input).1 = true <;> simp [Body.eval,Formula.eval,av,List.append_assoc]

/-- Core may swap operands and invert its branch polarity. -/
abbrev Implements (op : Cmp) (positive : Bool) (x y : Arg) (t : Test) : Prop :=
  t = ⟨op.edge positive,x,y⟩ ∨ t = ⟨(op.edge positive).flip,y,x⟩

theorem Implements.truth (h : Implements op positive x y t) (input : Inputs) :
    t.truth input = (op.eval (operand input x) (operand input y) == positive) := by
  apply Bool.eq_iff_iff.mpr
  rcases h with rfl | rfl <;> cases op <;> cases positive <;>
    simp [Test.truth,WordRelation.holds,WordRelation.flip,Cmp.eval,Cmp.edge,
      UInt64.lt_iff_toNat_lt,UInt64.le_iff_toNat_le,← UInt64.toNat_inj] <;> omega


/-- Track the lexical origin of each copied Core word. -/
abbrev Bank := Nat → Option Arg

def Bank.initial (k : Nat) : Bank := fun i => if i < k then some (.reg i) else none

def Bank.fetch (s : Bank) : Arg → Option Arg
  | .reg i => s i
  | .lit w => some (.lit w)

def Bank.put (s : Bank) (dst : Nat) (a : Arg) : Bank :=
  fun i => if dst = i then some a else s i

structure Stored (input : Inputs) (result : Nat) (s : Bank) (slots : Slots) : Prop where
  readAt : ∀ i a, s i = some a → slots[i]? = some (some (.word (operand input a)))
  fresh : s result = none → slots[result]? = some none

private theorem Stored.read (h : Stored input result s slots) (from_ : s.fetch src = some a) :
    readArg slots src = .ok (operand input a) := by
  cases src with
  | lit w => cases Option.some.inj from_; rfl
  | reg i => simp [readArg,liveAt,h.readAt i a from_,bind,Except.bind,pure,Except.pure]

private theorem Stored.put (h : Stored input result s slots) (bound : dst < slots.size) :
    Stored input result (s.put dst a) (slots.set! dst (some (.word (operand input a)))) := by
  constructor
  · intro i b from_
    by_cases same : dst = i
    · simp [Bank.put,same] at from_
      subst i
      simp [Array.set!_eq_setIfInBounds,bound,from_]
    · simpa [Array.set!_eq_setIfInBounds,same] using h.readAt i b (by simpa [Bank.put,same] using from_)
  · intro empty
    by_cases same : dst = result
    · simp [Bank.put,same] at empty
    · simpa [Array.set!_eq_setIfInBounds,same] using h.fresh (by simpa [Bank.put,same] using empty)

inductive Matches (code : Array Instr) (width result : Nat) : Nat → Bank → Body → Prop
  | negate (h : Matches code width result pc s (.branch a no yes)) :
    Matches code width result pc s (.branch (.negate a) yes no)
  | both (h : Matches code width result pc s (.branch a (.branch b yes no) no)) :
    Matches code width result pc s (.branch (.both a b) yes no)
  | either (h : Matches code width result pc s (.branch a yes (.branch b yes no))) :
    Matches code width result pc s (.branch (.either a b) yes no)
  | accept (at_ : code[pc]? = some (.ret true)) (out : s result = some a) :
    Matches code width result pc s (.exit (some a))
  | refuse (at_ : code[pc]? = some (.ret false)) (vacant : s result = none) :
    Matches code width result pc s (.exit none)
  | jump (at_ : code[pc]? = some (.jump dst)) (next : Matches code width result dst s tree) :
    Matches code width result pc s tree
  | copy (at_ : code[pc]? = some (.step (.set dst src) yes no)) (source : s.fetch src = some a)
      (inside : dst < width) (next : Matches code width result yes (s.put dst a) tree) :
    Matches code width result pc s tree
  | compare (at_ : code[pc]? = some (.step (.cmp op a b) yes no))
      (left : s.fetch a = some x) (right : s.fetch b = some y) (test : Implements op positive x y t)
      (pass : Matches code width result (if positive then yes else no) s l)
      (fail : Matches code width result (if positive then no else yes) s r) :
    Matches code width result pc s (.branch (.atom t) l r)

private def polarity (op : Cmp) (x y : Arg) (t : Test) :
    Option {positive // Implements op positive x y t} :=
  if h : Implements op true x y t then some ⟨true,h⟩
  else if h : Implements op false x y t then some ⟨false,h⟩
  else none

private structure Gate (code : Array Instr) (pc : Nat) (s : Bank) (f : Formula) where
  yes : Nat
  no : Nat
  join : ∀ {width result y n}, Matches code width result yes s y → Matches code width result no s n →
    Matches code width result pc s (.branch f y n)

/-- Read each lexical leaf once. Check the shared destination at a
    short circuit before continuing at the resulting pair of exits. -/
private def gate (code : Array Instr) (s : Bank) (pc : Nat) : (f : Formula) → Option (Gate code pc s f)
  | .atom t => do
    match at_ : code[pc]? with
    | some (.step (.cmp op a b) yes no) =>
      match left : s.fetch a, right : s.fetch b with
      | some x, some y =>
        let ⟨pos,proof⟩ ← polarity op x y t
        return ⟨if pos then yes else no,if pos then no else yes,fun h k => .compare at_ left right proof h k⟩
      | _,_ => none
    | _ => none
  | .negate a => do
    let g ← gate code s pc a
    return ⟨g.no,g.yes,fun h k => .negate (g.join k h)⟩
  | .both a b => do
    let first ← gate code s pc a
    let next ← gate code s first.yes b
    if same : next.no = first.no then
      return ⟨next.yes,next.no,fun h k => .both (first.join (next.join h k) (same ▸ k))⟩
    else none
  | .either a b => do
    let first ← gate code s pc a
    let next ← gate code s first.no b
    if same : next.yes = first.yes then
      return ⟨next.yes,next.no,fun h k => .either (first.join (same ▸ h) (next.join h k))⟩
    else none

private def derive (code : Array Instr) (width result : Nat) :
    (fuel pc : Nat) → (s : Bank) → (tree : Body) → Option (PLift (Matches code width result pc s tree))
  | 0,_,_,_ => none
  | k+1,pc,s,tree => do
    match at_ : code[pc]? with
    | some (.jump dst) =>
      return ⟨.jump at_ (← derive code width result k dst s tree).down⟩
    | some (.step (.set dst src) yes _) =>
      match source : s.fetch src with
      | none => none
      | some a =>
        if h : dst < width then
          return ⟨.copy at_ source h (← derive code width result k yes (s.put dst a) tree).down⟩
        else none
    | some (.ret false) =>
      match tree with
      | .exit none => if h : s result = none then return ⟨.refuse at_ h⟩ else none
      | _ => none
    | some (.ret true) =>
      match tree with
      | .exit (some a) =>
        if h : s result = some a then return ⟨.accept at_ h⟩ else none
      | _ => none
    | _ =>
      match tree with
      | .branch f y n =>
        let g ← gate code s pc f
        let pass ← derive code width result k g.yes s y
        let fail ← derive code width result k g.no s n
        return ⟨g.join pass.down fail.down⟩
      | .exit _ => none

/-- Each observed comparison is a real instruction, on the corresponding
    operands, with the taken edge expressed in the lexical polarity. -/
inductive Event (input : Inputs) (slots : Slots) : Instr → Trace → Prop
  | jump : Event input slots (.jump dst) []
  | copy : Event input slots (.step (.set dst a) y n) []
  | cmp (left : readArg slots a = .ok (operand input x)) (right : readArg slots b = .ok (operand input y))
      (test : Implements op positive x y t) :
    Event input slots (.step (.cmp op a b) yes no) [(t,op.eval (operand input x) (operand input y) == positive)]

/-- An instruction history with exact fuel, memory and lexical comparison trace. -/
inductive History (p : Checked) (policy : RunPolicy) (q : CheckedProc) (input : Inputs) (m : Memory) :
    Nat → Nat → Slots → Trace → Bool → Slots → Prop
  | ret (at_ : q.code[pc]? = some (.ret ok)) : History p policy q input m 1 pc slots [] ok slots
  | next (at_ : q.code[pc]? = some ins) (event : Event input slots ins e)
      (step : Machine.advance p policy ⟨q,pc,slots⟩ [] m = .ok (.next ⟨q,dst,s⟩ [] m))
      (tail : History p policy q input m k dst s es ok out) :
    History p policy q input m (k+1) pc slots (e ++ es) ok out

theorem History.exec (history : History p policy q input m fuel pc slots trace ok out) (extra : Nat) :
    Machine.exec p policy (extra+fuel) ⟨q,pc,slots⟩ [] m = .ok (.returned ok out,m) := by
  induction history with
  | ret at_ => simp [Machine.exec,Machine.advance,at_,bind,Except.bind,pure,Except.pure]
  | next _ _ step _ ih => simp [← Nat.add_assoc,Machine.exec,step,bind,Except.bind,ih]

def Publishes (idx : Nat) (out : Slots) (value : Option UInt64) :=
  out[idx]? = some (value.map Value.word)

def Realizes (p : Checked) (policy : RunPolicy) (q : CheckedProc) (input : Inputs) (m : Memory)
    (pc idx : Nat) (slots : Slots) (observed : Option UInt64 × Trace) :=
  ∃ fuel out, History p policy q input m fuel pc slots observed.2 observed.1.isSome out ∧
    Publishes idx out observed.1

private theorem Matches.realizes (h : Matches q.code width result pc s tree)
    (bound : width ≤ slots.size) (stored : Stored input result s slots) :
    Realizes p policy q input m pc result slots (tree.eval input) := by
  induction h generalizing slots with
  | negate _ ih => rw [Body.negate]; exact ih bound stored
  | both _ ih => rw [Body.both]; exact ih bound stored
  | either _ ih => rw [Body.either]; exact ih bound stored
  | accept at_ out => exact ⟨_,_,.ret at_,stored.readAt _ _ out⟩
  | refuse at_ vacant => exact ⟨_,_,.ret at_,stored.fresh vacant⟩
  | jump at_ _ ih =>
    obtain ⟨_,_,history,pub⟩ := ih bound stored
    exact ⟨_,_,.next at_ .jump (by simp [Machine.advance,at_,pure,Except.pure]) history,pub⟩
  | copy at_ from_ inside _ ih =>
    obtain ⟨_,_,history,pub⟩ := ih (by simpa using bound) (stored.put (Nat.lt_of_lt_of_le inside bound))
    refine ⟨_,_,.next at_ .copy ?_ history,pub⟩
    simp [Machine.advance,at_,runOp,stored.read from_,bind,Except.bind,pure,Except.pure]
  | @compare pc x y op positive t yes no s l r a b at_ left right test pass fail ih₁ ih₂ =>
    have value := test.truth input
    let bit := op.eval (operand input x) (operand input y)
    have event := Event.cmp (yes := yes) (no := no) (stored.read left) (stored.read right) test
    have step : Machine.advance p policy ⟨q,pc,slots⟩ [] m =
        .ok (.next ⟨q,if bit then yes else no,slots⟩ [] m) := by
      simp [Machine.advance,at_,runOp,stored.read left,stored.read right,bind,Except.bind,pure,Except.pure,bit]
    have address (b : Bool) : (if b then yes else no) =
        if (b == positive) then (if positive then yes else no) else (if positive then no else yes) := by
      cases b <;> cases positive <;> rfl
    rw [address bit,←value] at step
    rw [←value] at event
    by_cases answer : t.truth input = true
    · obtain ⟨_,_,history,pub⟩ := ih₁ bound stored
      simp only [Body.eval,Formula.eval,answer,↓reduceIte,answer] at step event ⊢
      exact ⟨_,_,.next at_ event step history,pub⟩
    · obtain ⟨_,_,history,pub⟩ := ih₂ bound stored
      simp [Body.eval,Formula.eval,answer] at step event ⊢
      exact ⟨_,_,.next at_ event step history,pub⟩


structure Certificate (s : Source) (q : CheckedProc) where
  body : Body
  authored : Body.read s = some body
  arity : q.decl.args.length = s.fn.params.size + 1
  matched : Matches q.code q.decl.slots.length s.fn.params.size 0 (Bank.initial s.fn.params.size) body

/-- Check an entry with one result against its independently interpreted
    Boolean expression. Comparisons must agree on both continuations. -/
def certify (s : Source) (q : CheckedProc) : Option (Certificate s q) := do
  match h : Body.read s with
  | none => none
  | some b =>
    let k := s.fn.params.size
    if arity : q.decl.args.length = k + 1 then
      let checked ← derive q.code q.decl.slots.length k q.code.size 0 (Bank.initial k) b
      return ⟨b,h,arity,checked.down⟩
    else none

structure Arguments (arity : Nat) (input : Inputs) (args : Slots) : Prop where
  count : args.size = arity+1
  live : ∀ i < arity, args[i]? = some (some (.word (input i)))
  vacant : args[arity]? = some none

/-- Every accepted worker terminates, and its actual branch history
    consumes precisely the source trace in lexical evaluation order. -/
theorem Certificate.history (cert : Certificate s q) (values : Arguments s.fn.params.size input args) :
    Realizes p policy q input m 0 s.fn.params.size (entrySlots q args) (cert.body.eval input) := by
  apply cert.matched.realizes
  · simp [Proc.slots,entrySlots,cert.arity,values.count]
  constructor
  · intro i a original
    unfold Bank.initial at original
    split at original
    · rename_i inside
      cases Option.some.inj original
      rw [entrySlots,Array.getElem?_append_left (by rw [values.count]; omega)]
      exact values.live i inside
    · contradiction
  · intro _
    rw [entrySlots,Array.getElem?_append_left (by rw [values.count]; omega)]
    exact values.vacant

/-- The ordinary exit and published word come from the lexical body for
    every input. The execution preserves memory on both returns. -/
theorem Certificate.exec (cert : Certificate s q) (values : Arguments s.fn.params.size input args) :
    let answer := (cert.body.eval input).1
    ∃ fuel out, (∀ extra, Machine.exec p policy (extra+fuel) (Machine.frame q args) [] m =
      .ok (.returned answer.isSome out,m)) ∧
      Publishes s.fn.params.size out answer := by
  obtain ⟨_,_,history,published⟩ := cert.history (p := p) (policy := policy) (m := m) values
  exact ⟨_,_,history.exec,published⟩

/-- A certificate for the actual root of a captured source closure. -/
structure FileCertificate (files : Vive.Source.Files) (root : String) where
  translation : ViveProofs.Surface.Translation files root
  source : Source
  proc : CheckedProc
  lookup : Vive.Compiler.Correspondence.fileCatalog files translation.input root = .ok (some (.value source))
  selected : translation.selected.graph.findProc? root = some proc
  checked : Certificate source proc

def certifyFile (files : Vive.Source.Files) (root : String) : Result (FileCertificate files root) := do
  let tr ← ViveProofs.Surface.certify files root
  match src : Vive.Compiler.Correspondence.fileCatalog files tr.input root, item : tr.selected.graph.findProc? root with
  | .ok (some (.value source)), some proc =>
    let some checked := certify source proc | throw s!"'{root}': unsupported Boolean body or mismatching instructions"
    return ⟨tr,source,proc,src,item,checked⟩
  | .error e, _ => throw e
  | _, _ => throw s!"'{root}': expected a selected brace function"

end ViveProofs.Expressions.Boolean

