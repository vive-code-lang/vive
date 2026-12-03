-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Conversion.Terms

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
  | .binary32 => some (Test.ofCmp .le x (.lit 0xffffffff))
  | .binary64 => none

def scalar? (tbl : Table) (d : Nat) : ScalarInstr → Option Action
  | .copy src => do return assign d (← tbl.get src)
  | .fromBits p a => do
    let x ← tbl.word? a
    return ⟨some (d, .fp p (.pattern x)), limits p x⟩
  | .bits p i => do return assign d (.bits p (← tbl.float? p i))
  | .ofWord p a => do return assign d (.fp p (.ofWord (← tbl.word? a)))
  | .convert src dst i => do return assign d (.fp dst (.convert src (← tbl.float? src i)))
  | .neg p i => do return assign d (.fp p (.neg (← tbl.float? p i)))
  | .sqrt p i => do return assign d (.fp p (.sqrt (← tbl.float? p i)))
  | .binary p op i j => do return assign d (.fp p (.binary op (← tbl.float? p i) (← tbl.float? p j)))
  | .fma p i j k => do return assign d (.fp p (.fma (← tbl.float? p i) (← tbl.float? p j) (← tbl.float? p k)))
  | _ => none

def action? (tbl : Table) : Op → Option Action
  | .scalar d op => scalar? tbl d op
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

/-- Fuel bounds the maximum number of instructions needed to reach
    either returned outcome from this source site. -/
inductive Path (q : CheckedProc) (out : Nat) : Nat → Nat → Table → Tree → Prop where
  | ok (site : q.code[pc]? = some (.ret true)) (value : tbl.get out = some v) : Path q out (n+1) pc tbl (.accept v)
  | err (site : q.code[pc]? = some (.ret false)) : Path q out (n+1) pc tbl .reject
  | jump (site : q.code[pc]? = some (.jump dst)) (next : Path q out n dst tbl t) : Path q out (n+1) pc tbl t
  | always (site : q.code[pc]? = some (.step op y z)) (action : action? tbl op = some a)
      (sure : a.test = none) (next : Path q out n y (update tbl a) t) : Path q out (n+1) pc tbl t
  | cases (site : q.code[pc]? = some (.step op y z)) (action : action? tbl op = some a) (test : a.test = some c)
      (yes : Path q out n y (update tbl a) left) (no : Path q out n z tbl right) :
      Path q out (n+1) pc tbl (.branch c left right)

private def descend (c : Test) : Option Tree → Option (Option Tree × Option Tree)
  | none => some (none, none)
  | some (.branch t a b) => if t = c then some (some a, some b) else none
  | _ => none

private def readWith (q : CheckedProc) (out : Nat) : (n pc : Nat) → (tbl : Table) → Option Tree →
    Option {t // Path q out n pc tbl t}
  | 0, _, _, _ => none
  | n+1, pc, tbl, expected =>
    match here : q.code[pc]? with
    | some (.ret true) => do
      let ⟨x, got⟩ ← (tbl.get out).attach
      return ⟨.accept x, .ok here got⟩
    | some (.ret false) => some ⟨.reject, .err here⟩
    | some (.jump to_) => do
      let rest ← readWith q out n to_ tbl expected
      return ⟨rest.val, .jump here rest.property⟩
    | some (.step op y z) => do
      let ⟨a, action⟩ ← (action? tbl op).attach
      match branch : a.test with
      | none =>
        let yes ← readWith q out n y (update tbl a) expected
        return ⟨_, .always here action branch yes.property⟩
      | some c =>
        let (l, r) ← descend c expected
        let yes ← readWith q out n y (update tbl a) l
        let no ← readWith q out n z tbl r
        return ⟨.branch c yes.val no.val, .cases here action branch yes.property no.property⟩
    | _ => none

def read (q : CheckedProc) (out n pc : Nat) (tbl : Table) : Option {t // Path q out n pc tbl t} :=
  readWith q out n pc tbl none

abbrev Computes (q : CheckedProc) (out : Nat) := Path q out q.code.size 0 (initial q)

def recognize? (q : CheckedProc) (out : Nat) (tree : Tree) : Option (PLift (Computes q out tree)) := do
  let actual ← readWith q out q.code.size 0 (initial q) (some tree)
  if eq : actual.val = tree then return ⟨eq ▸ actual.property⟩ else none

end Vive.Compiler.Correspondence.Conversion
