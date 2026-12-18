-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Optimize.Elision.Form
import Vive.Core.IR.Comparison

namespace Vive.Core.Optimizer.Elision

/-- An instruction guarantees `after(new) + before(old) ≥ 0` if its
    prerequisite holds in the old frame. -/
structure Rule where
  before : Form
  after : Form := .literal 0
  needs : Form := .literal 0
  deriving Inhabited

/-- Remove a positive multiple of a known inequality from the demand.
    The remaining terms must all denote unchanged homes. -/
def Rule.reduce (r : Rule) (g : Form) (writes : List Nat) (k : Nat) : Option (List Form) :=
  let rest := g.plus r.after (-(k:Int))
  if rest.Untouched writes then
    let need := rest.plus r.before (-(k:Int))
    some (if r.needs.obvious then [need] else [need,r.needs])
  else none

namespace Rule

def lo (dst : Variable) (rhs : Form) (needs := Form.literal 0) : Rule :=
  ⟨(Form.literal 0).plus rhs (-1),.term dst,needs⟩

def hi (dst : Variable) (rhs : Form) (needs := Form.literal 0) (scale : Nat := 1) : Rule :=
  ⟨rhs,(Form.literal 0).plus (.term dst) (-(scale:Int)),needs⟩

def add (d : Nat) (z : Form) : List Rule :=
  [hi (.word d) z,lo (.word d) z ((.literal (IntegerBounds.upper false 64) : Form).plus z (-1))]

def mul (d : Nat) (x : Arg) (k : Nat) := add d ((Form.literal 0).plus (.arg x) k)

def arithmetic (d : Nat) (x y : Arg) : Bin → List Rule
  | .add => add d ((.arg x : Form).plus (.arg y))
  | .band => [hi (.word d) (.arg x),hi (.word d) (.arg y)]
  | .sub =>
    let z := (.arg x : Form).plus (.arg y) (-1)
    [lo (.word d) z,hi (.word d) z z]
  | .mul => match x,y with
    | .lit k,a | a,.lit k => mul d a k.toNat
    | _,_ => []
  | .shl => match y with | .lit k => mul d x (2^(k.toNat%64)) | _ => []
  | .shr => match y with | .lit k => [hi (.word d) (.arg x) (scale := 2^(k.toNat%64))] | _ => []
  | _ => []

def order (x y : Arg) (gap : Nat) : Rule :=
  {before := ((Form.arg y).plus (.arg x) (-1)).plus (.literal gap) (-1)}

def strict (x y : Arg) : Rule := {order x y 1 with needs := (order x y 0).before}

def compare (x y : Arg) (fn : Cmp) (ok : Bool) : List Rule :=
  match fn.edge ok with
  | .less => [order x y 1]
  | .atLeast => [order y x 0]
  | .atMost => [order x y 0]
  | .greater => [order y x 1]
  | .equal => [order x y 0,order y x 0]
  | .different => [strict x y,strict y x]

def instruction (slots : Nat) (op : Op) (ok : Bool) : List Rule :=
  match op with
  | .reserve d x | .alloc d x => if ok && d < slots then [lo (.size d) (.arg x)] else []
  | .fromWords d xs => if ok && d < slots then [lo (.size d) (.literal xs.length)] else []
  | .set d x => if d < slots then [lo (.word d) (.arg x),hi (.word d) (.arg x)] else []
  | .len d v => [hi (.word d) (.term (.size v))]
  | .bin fn d x y => if d < slots then arithmetic d x y fn else []
  | .divmod q r x (.lit k) =>
    if q != r && k != 0 then [hi (.word q) (.arg x) (scale := k.toNat)] else []
  | .cmp cmp x y => compare x y cmp ok
  | .load _ v i | .store v i _ => if ok then [{before := .within v i 1}] else []
  | .byteLoad d v i l =>
    if ok then [{before := .within v i l.bytes},hi (.word d) (.literal l.maxValue.toNat)] else []
  | .byteStore v i _ l | .octetLoad _ v i l =>
    if ok then [{before := .within v i l.bytes}] else []
  | _ => []

/-- A stride suggested by the loop scheduler affects which combination
    is tried. Every multiplier must still work on the original edge. -/
def factors (r : Rule) (g : Form) (hints : List Nat) : List Nat :=
  let basis := if r.after.terms.isEmpty then r.before else r.after
  let cancel := basis.terms.filterMap fun (x,k) =>
    let n := (g.coeff x / k).toNat
    if n == 0 then none else some n
  -- To show y ≥ c from x ≥ d with d ≥ c, ask for
  -- y - x ≥ c - d. The two lower bounds need not share a variable.
  let transfer := match g.terms,r.before.terms with
    | [(_,a)],[(_,b)] => r.after.terms.isEmpty && a == b && a > 0 &&
        g.offset < 0 && r.before.offset ≤ g.offset
    -- A comparison can supply the length for a unit access before
    -- an earlier assignment discharges the index.
    | [(.word _,i),(.size _,s)],words =>
        r.after.terms.isEmpty && cancel.isEmpty && g.offset == -1 && i == -1 && s == 1 &&
          words.any (fun term => (term.1 matches .word _) && term.2 == 1)
    | _,_ => false
  (cancel ++ (if transfer then 1 :: hints else hints)).eraseDups

end Rule
end Vive.Core.Optimizer.Elision
