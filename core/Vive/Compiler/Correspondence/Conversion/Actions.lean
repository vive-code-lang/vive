-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Conversion.Calls
import Vive.Core.Truncation

/-!
# Reading a conversion's expression tree from its selected worker

The reader substitutes source operands in execution order, taking a
fresh table of symbolic slot values down each comparison edge. The
binary32 import records its high-bit check. An ordinary return picks
the designated output expression and a refusal has its own leaf.

`Computes` records the exact instruction at every reached site and
the action producing the new value or test. Comparing the resulting
decision tree against a library formula eliminates internal labels
and slots while retaining the tests and returned values.
-/

namespace Vive.Compiler.Correspondence.Conversion

open Core Reference
open IEEE (Precision Raw)
open Lexical (Term Test)

structure Action where
  write : Option (Nat × Expression)
  test : Option Test := none

def assign (i : Nat) (value : Expression) : Action := { write := some (i, value) }

def limits (p : Precision) (x : Term) : Option Test :=
  match p with
  | .binary32 =>
    let known := match x with | .lit n => decide (n.toNat < 2^32) | _ => false
    if known then none else some (Test.ofCmp .le x (.lit 0xffffffff))
  | .binary64 => none

def castResult (dst : IntDomain) (x : Term) : Expression :=
  if dst == .octet then .octet x else .word x

namespace Truncation

def symbolic : Core.Truncation.Words Term Term where
  lit := .lit
  bin := .bin
  cmp f x y := .choose (.ofCmp f x y) (.lit 1) (.lit 0)
  either := .bin .bor
  andNot a b := .bin .band (.bin .xor b (.lit 1)) a
  select b x y := .choose (.ofCmp .eq b (.lit 1)) x y

def test (p : Precision) (d : IntDomain) (x : Term) :=
  Test.ofCmp .eq (symbolic.refuses p x (Core.Truncation.range p d)) (.lit 0)

def value (p : Precision) (d : IntDomain) (x : Term) :=
  castResult d (symbolic.value p x d)

def read? (tbl : Table) (dst : Nat) (p : Precision) (d : IntDomain) (src : Nat) : Option Action := do
  let .word x := Expression.bits p (← tbl.float? p src) | none
  guard (d.rep.lower ≤ d.lo ∧ d.lo ≤ d.hi ∧ d.hi ≤ d.rep.upper)
  return ⟨some (dst,value p d x), some (test p d x)⟩

end Truncation

def scalar? (tbl : Table) (d : Nat) : ScalarInstr → Option Action
  | .copy src => do return assign d (← tbl.get src)
  | .fromBits p a => do
    let x ← tbl.word? a
    return ⟨some (d, .fp p (.pattern x)), limits p x⟩
  | .bits p i => do return assign d (.bits p (← tbl.float? p i))
  | .ofInt p r a => do return assign d (.fp p (.ofInt r (← tbl.integer? a)))
  | .convert src dst i => do return assign d (.fp dst (.convert src (← tbl.float? src i)))
  | .neg p i => do return assign d (.fp p (.neg (← tbl.float? p i)))
  | .sqrt p i => do return assign d (.fp p (.sqrt (← tbl.float? p i)))
  | .binary p op i j => do return assign d (.fp p (.binary op (← tbl.float? p i) (← tbl.float? p j)))
  | .fma p i j k => do return assign d (.fp p (.fma (← tbl.float? p i) (← tbl.float? p j) (← tbl.float? p k)))
  | _ => none

/-- Octet storage already retains just the low eight bits. -/
def bitsResult (dst : IntDomain) (x : Term) : Expression :=
  if dst == .octet then .octet x else .word (widen dst.rep x)

/-- Translate the overlap of the source and target intervals to zero.
    A single unsigned comparison tests either signedness. -/
def castTest (src : IntRep) (dst : IntDomain) (x : Term) : Test :=
  let lo := max src.lower dst.lo
  let hi := min src.upper dst.hi
  if hi < lo then .ofCmp .eq (.lit 0) (.lit 1)
  else .ofCmp .le (.bin .sub x (.lit (intWord lo))) (.lit (intWord (hi-lo)))

def wordOrder? (op : IntOp) : Option IR.Cmp :=
  if op.src = IntDomain.word.rep ∧ op.dst = .word then
    match op.fn with
    | .eq => some .eq | .lt => some .lt | .le => some .le
    | _ => none
  else none

def integer? (tbl : Table) (dst : Nat) (op : IntOp) (x y : Arg) : Option Action := do
  let raw ← tbl.integer? x
  if let some cmp := wordOrder? op then
    let other ← tbl.integer? y
    return assign dst (.word (Term.choose (.ofCmp cmp raw other) (.lit 1) (.lit 0)))
  let value := widen op.src raw
  if y = .lit 0 then
    match op.fn with
    | .bits => some (assign dst (bitsResult op.dst value))
    | .cast =>
      if op.dst.rep.lower ≤ op.dst.lo ∧ op.dst.lo ≤ op.dst.hi ∧ op.dst.hi ≤ op.dst.rep.upper then
        return ⟨some (dst,castResult op.dst value),some (castTest op.src op.dst value)⟩
      none
    | _ => none
  else none

def action? (tbl : Table) : Op → Option Action
  | .scalar d (.integer op x y) => integer? tbl d op x y
  | .scalar d (.toInt p dom i) => Truncation.read? tbl d p dom i
  | .scalar d op => scalar? tbl d op
  | .countZeros side d a => do return assign d (.word (.count side (← tbl.word? a)))
  | .set d a => do return assign d (.word (← tbl.word? a))
  | .bin op d x y => do return assign d (.word (.bin op (← tbl.word? x) (← tbl.word? y)))
  | .cmp op x y => do return ⟨none, some (Test.ofCmp op (← tbl.word? x) (← tbl.word? y))⟩
  | .select cmp d x y t n => do
    let test := Test.ofCmp cmp (← tbl.word? x) (← tbl.word? y)
    return assign d (.word (Term.choose test (← tbl.word? t) (← tbl.word? n)))
  | _ => none

def update (tbl : Table) (act : Action) : Table :=
  match act.write with
  | none => tbl
  | some (i, x) => tbl.set! i (some x)

/-- Fuel bounds the number of instructions through the whole stack
    up to the observed root return. -/
inductive Walk (find : Lookup) (out : Nat) : Nat → CheckedProc → Nat → Table → List Pending → Tree → Prop where
  | ok (site : q.code[pc]? = some (.ret true)) (value : tbl.get out = some v) :
      Walk find out (n+1) q pc tbl [] (.accept v)
  | err (site : q.code[pc]? = some (.ret false)) : Walk find out (n+1) q pc tbl [] .reject
  | return_ (site : q.code[pc]? = some (.ret ok)) (pending : Pending)
      (next : Walk find out n pending.proc (pending.target ok) (pending.restored tbl) stack t) :
      Walk find out (n+1) q pc tbl (pending :: stack) t
  | jump (site : q.code[pc]? = some (.jump dst)) (next : Walk find out n q dst tbl stack t) :
      Walk find out (n+1) q pc tbl stack t
  | clear (site : q.code[pc]? = some (.step (.clear d) y z))
      (next : Walk find out n q y (tbl.set! d none) stack t) : Walk find out (n+1) q pc tbl stack t
  | move (site : q.code[pc]? = some (.step (.move src d) y z)) (found : tbl.get src = some v)
      (next : Walk find out n q y ((tbl.set! src none).set! d (some v)) stack t) : Walk find out (n+1) q pc tbl stack t
  | call (site : q.code[pc]? = some (.step (.call name ts xs []) y z)) (target : find name = some child)
      (local_ : child.decl.nativeLeaf.isNone)
      (next : Walk find out n child 0 (entered tbl child xs) (parked q tbl xs y z :: stack) t) :
      Walk find out (n+1) q pc tbl stack t
  | always (site : q.code[pc]? = some (.step op y z)) (action : action? tbl op = some a)
      (sure : a.test = none) (next : Walk find out n q y (update tbl a) stack t) : Walk find out (n+1) q pc tbl stack t
  | cases (site : q.code[pc]? = some (.step op y z)) (action : action? tbl op = some a) (test : a.test = some c)
      (yes : Walk find out n q y (update tbl a) stack left) (no : Walk find out n q z tbl stack right) :
      Walk find out (n+1) q pc tbl stack (.branch c left right)

private inductive Shape where
  | any
  | guards
  | given (tree : Tree)

private def descend (c : Test) : Shape → Option (Shape × Shape)
  | .any => some (.any, .any)
  | .guards => some (.guards, .given .reject)
  | .given (.branch t a b) => if t = c then some (.given a, .given b) else none
  | _ => none

private def readWith (find : Lookup) (out : Nat) :
    (n : Nat) → (q : CheckedProc) → (pc : Nat) → (tbl : Table) → (stack : List Pending) → Shape →
    Option {t // Walk find out n q pc tbl stack t}
  | 0, _, _, _, _, _ => none
  | n+1, q, pc, tbl, stack, expected =>
    match here : q.code[pc]?, stack with
    | some (.ret true), [] => do
      let ⟨x, got⟩ ← (tbl.get out).attach
      return ⟨.accept x, .ok here got⟩
    | some (.ret false), [] => some ⟨.reject, .err here⟩
    | some (.ret ok), k::ks => do
      let ret ← readWith find out n k.proc (k.target ok) (k.restored tbl) ks expected
      return ⟨_, .return_ here k ret.property⟩
    | some (.jump to_), ks => do
      let rest ← readWith find out n q to_ tbl ks expected
      return ⟨rest.val, .jump here rest.property⟩
    | some (.step (.clear d) y _), ks => do
      let next ← readWith find out n q y (tbl.set! d none) ks expected
      return ⟨_, .clear here next.property⟩
    | some (.step (.move src d) y _), ks => do
      let ⟨v, found⟩ ← (tbl.get src).attach
      let next ← readWith find out n q y ((tbl.set! src none).set! d (some v)) ks expected
      return ⟨_, .move here found next.property⟩
    | some (.step (.call name _ xs []) y z), ks => do
      let ⟨child, callee⟩ ← (find name).attach
      if ok : child.decl.nativeLeaf.isNone then
        let next ← readWith find out n child 0 (entered tbl child xs) (parked q tbl xs y z :: ks) expected
        return ⟨_, .call here callee ok next.property⟩
      else none
    | some (.step op y z), ks => do
      let ⟨a, action⟩ ← (action? tbl op).attach
      match branch : a.test with
      | none =>
        let yes ← readWith find out n q y (update tbl a) ks expected
        return ⟨_, .always here action branch yes.property⟩
      | some c =>
        let (l, r) ← descend c expected
        let yes ← readWith find out n q y (update tbl a) ks l
        let no ← readWith find out n q z tbl ks r
        return ⟨.branch c yes.val no.val, .cases here action branch yes.property no.property⟩
    | _, _ => none

abbrev Path (q : CheckedProc) (out n pc : Nat) (tbl : Table) := Walk (fun _ => none) out n q pc tbl []

def read (q : CheckedProc) (out n pc : Nat) (tbl : Table) : Option {t // Path q out n pc tbl t} :=
  readWith (fun _ => none) out n q pc tbl [] .any

abbrev Computes (q : CheckedProc) (out : Nat) := Path q out q.code.size 0 (initial q)

private def recognize (find : Lookup) (q : CheckedProc) (out n : Nat) (tree : Tree) :
    Option (PLift (Walk find out n q 0 (initial q) [] tree)) := do
  let actual ← readWith find out n q 0 (initial q) [] (.given tree)
  if eq : actual.val = tree then return ⟨eq ▸ actual.property⟩ else none

def recognize? (q : CheckedProc) (out : Nat) (tree : Tree) : Option (PLift (Computes q out tree)) :=
  recognize (fun _ => none) q out q.code.size tree

structure Program (p : Checked) (q : CheckedProc) (out : Nat) (tree : Tree) where
  fuel : Nat
  walk : Walk p.findProc? out fuel q 0 (initial q) [] tree

private def readShape (p : Checked) (q : CheckedProc) (out : Nat) (shape : Shape) :
    Option (Σ tree, Program p q out tree) := do
  let n ← budget p q
  let actual ← readWith p.findProc? out n q 0 (initial q) [] shape
  return ⟨actual.val, n, actual.property⟩

/-- Recover a formula with the proposed branching structure. Leaves
    come from the selected source and its ordinary callees. -/
def readProgram (p : Checked) (q : CheckedProc) (out : Nat) (shape : Tree) :=
  readShape p q out (.given shape)

/-- Follow a chain of input guards. The failure path of each guard
    must reach a leaf directly, keeping discovery linear in branch
    count even when many paths share subsequent instructions. -/
def readGuards (p : Checked) (q : CheckedProc) (out : Nat) :=
  readShape p q out .guards

def recognizeProgram? (p : Checked) (q : CheckedProc) (out : Nat) (tree : Tree) :
    Option (Program p q out tree) := do
  let ⟨actual, program⟩ ← readProgram p q out tree
  if eq : actual = tree then return eq ▸ program else none

end Vive.Compiler.Correspondence.Conversion
