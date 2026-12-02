-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Optimize.Elision.Form
import Vive.Core.Optimize.Inputs

namespace Vive.Core.Optimizer.Elision

/-- An instruction guarantees `after(new) + before(old) ≥ 0` if its
    prerequisite holds in the old frame. -/
structure Rule where
  before : Form
  after : Form := .literal 0
  needs : Form := .literal 0
  deriving Inhabited

def Rule.valid (r : Rule) (s t : Values) :=
  0 ≤ r.needs.eval s → 0 ≤ r.after.eval t + r.before.eval s

/-- Remove a positive multiple of a known inequality from the demand.
    The remaining terms must all denote unchanged homes. -/
def Rule.reduce (r : Rule) (g : Form) (writes : List Nat) (k : Nat) : Option (List Form) :=
  let rest := g.plus r.after (-(k:Int))
  if rest.untouched writes then
    let need := rest.plus r.before (-(k:Int))
    some (if r.needs.obvious then [need] else [need,r.needs])
  else none

theorem Rule.reduce_sound (r : Rule) (eq : ∀ x : Variable, x.slot ∉ writes → t x = s x)
    (bound : Form.Ranges s) (valid : r.valid s t) (hit : r.reduce g writes k = some required)
    (previous : ∀ f ∈ required, 0 ≤ f.eval s) : 0 ≤ g.eval t := by
  unfold reduce at hit
  dsimp only at hit
  split at hit <;> try contradiction
  rename_i kept
  let rest := g.plus r.after (-(k:Int))
  have same : rest.eval t = rest.eval s := Form.frame eq kept
  have both : 0 ≤ (rest.plus r.before (-(k:Int))).eval s ∧ 0 ≤ r.needs.eval s := by
    split at hit
    · rename_i yes
      cases hit
      exact ⟨previous _ (by simp [rest]),Form.obvious_sound bound yes⟩
    · cases hit
      exact ⟨previous _ (by simp [rest]),previous _ (by simp)⟩
  have scaled := Int.mul_nonneg (show 0 ≤ (k : Int) by omega) (valid both.2)
  have reduced := both.1
  rw [Form.eval_plus,← same] at reduced
  simp only [rest,Form.eval_plus,Int.neg_mul,Int.mul_add] at reduced scaled
  omega

namespace Rule

def lo (dst : Variable) (rhs : Form) (needs := Form.literal 0) : Rule :=
  ⟨(Form.literal 0).plus rhs (-1),.term dst,needs⟩

def hi (dst : Variable) (rhs : Form) (needs := Form.literal 0) (scale : Nat := 1) : Rule :=
  ⟨rhs,(Form.literal 0).plus (.term dst) (-(scale:Int)),needs⟩

def add (d : Nat) (z : Form) : List Rule :=
  [hi (.word d) z,lo (.word d) z ((.literal (2^64 - 1) : Form).plus z (-1))]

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

def compare (x y : Arg) : Cmp → Bool → List Rule
  | .lt, true => [order x y 1]
  | .lt, false => [order y x 0]
  | .le, true => [order x y 0]
  | .le, false => [order y x 1]
  | .eq, true => [order x y 0,order y x 0]
  | .eq, false => [strict x y, strict y x]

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

end Rule
end Vive.Core.Optimizer.Elision
