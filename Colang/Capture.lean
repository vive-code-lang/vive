import Std

/-!
A closure-converted expression fragment. A thunk names the expression it captures
and a path to execute on that value when called. Region numbers and the capture
footprint are inferred by the checker. A new stack cell extends the input with
a pair of its address and the previous input.
-/
namespace Colang.Capture

inductive Op where
  | first | second | load
  deriving Repr, DecidableEq

abbrev Path := List Op

inductive Expr where
  | input
  | lit (n : Nat)
  | pair (a b : Expr)
  | bind (value body : Expr)
  | apply (op : Op) (arg : Expr)
  | thunk (capture : Expr) (body : Path)
  | force (closure : Expr)
  | cell (initial : Nat) (body : Expr)
  deriving Repr, DecidableEq

inductive Value where
  | num (n : Nat)
  | addr (k : Nat)
  | pair (a b : Value)
  | closure (env : Value) (body : Path)
  deriving Repr, DecidableEq

inductive Fault where
  | badOperand
  | dangling (address : Nat)
  deriving Repr, DecidableEq

abbrev Heap := Array Nat

def Op.exec (h : Heap) : Op → Value → Except Fault Value
  | .first, .pair a _ => .ok a
  | .second, .pair _ b => .ok b
  | .load, .addr k => match h[k]? with
    | some n => .ok (.num n)
    | none => .error (.dangling k)
  | _, _ => .error .badOperand

def runPath (h : Heap) (v : Value) : Path → Except Fault Value
  | [] => .ok v
  | op :: rest => do runPath h (← op.exec h v) rest

def Value.call (h : Heap) : Value → Except Fault Value
  | .closure env body => runPath h env body
  | _ => .error .badOperand

/-- The raw machine pops the cell simply by returning to the previous heap.
    It performs no reachability or escape check. -/
def Expr.eval (h : Heap) (input : Value) : Expr → Except Fault Value
  | .input => .ok input
  | .lit n => .ok (.num n)
  | .pair a b => do return .pair (← a.eval h input) (← b.eval h input)
  | .bind value body => do body.eval h (.pair (← value.eval h input) input)
  | .apply op arg => do op.exec h (← arg.eval h input)
  | .thunk capture body => do return .closure (← capture.eval h input) body
  | .force arg => do (← arg.eval h input).call h
  | .cell initial body => body.eval (h.push initial) (.pair (.addr h.size) input)

inductive Ty where
  | num
  | ref (region : Nat)
  | pair (a b : Ty)
  | thunk (env result : Ty)
  deriving Repr, DecidableEq

/-- Only a thunk's captured environment stores addresses at rest. Its body is
    checked separately for the type it produces when forced. -/
def Ty.mentions (region : Nat) : Ty → Bool
  | .num => false
  | .ref k => k == region
  | .pair a b => a.mentions region || b.mentions region
  | .thunk env _ => env.mentions region

def Op.infer : Op → Ty → Option Ty
  | .first, .pair a _ => some a
  | .second, .pair _ b => some b
  | .load, .ref _ => some .num
  | _, _ => none

def inferPath (input : Ty) : Path → Option Ty
  | [] => some input
  | op :: rest => do inferPath (← op.infer input) rest

/-- The scope exit checks the result type, including transitive captures.
    Taking a field before this point can shrink the footprint. -/
def Expr.check (depth : Nat) (input : Ty) : Expr → Option Ty
  | .input => some input
  | .lit _ => some .num
  | .pair a b => do return .pair (← a.check depth input) (← b.check depth input)
  | .bind value body => do body.check depth (.pair (← value.check depth input) input)
  | .apply op arg => do op.infer (← arg.check depth input)
  | .thunk capture body => do
    let env ← capture.check depth input
    return .thunk env (← inferPath env body)
  | .force arg => do
    let .thunk _ result ← arg.check depth input | none
    return result
  | .cell _ body => do
    let result ← body.check (depth + 1) (.pair (.ref depth) input)
    if result.mentions depth then none else some result

/-- The shape of an actual value, validity of every stored address in the
    current heap, and checked body of every stored closure. -/
inductive Fits (depth : Nat) : Value → Ty → Prop where
  | num : Fits depth (.num n) .num
  | ref : k < depth → Fits depth (.addr k) (.ref k)
  | pair : Fits depth a ta → Fits depth b tb → Fits depth (.pair a b) (.pair ta tb)
  | closure : Fits depth env envTy → inferPath envTy body = some result →
    Fits depth (.closure env body) (.thunk envTy result)

private theorem Fits.push (ok : Fits depth val ty) : Fits (depth + 1) val ty := by
  induction ok with
  | num => exact .num
  | ref h => exact .ref (by omega)
  | pair _ _ ia ib => exact .pair ia ib
  | closure _ body ih => exact .closure ih body

private theorem Fits.pop (ok : Fits (depth + 1) val ty) (clean : ty.mentions depth = false) :
    Fits depth val ty := by
  induction ok with
  | num => exact .num
  | ref h =>
    simp [Ty.mentions] at clean
    exact .ref (by omega)
  | pair _ _ ia ib =>
    simp [Ty.mentions] at clean
    exact .pair (ia clean.1) (ib clean.2)
  | closure _ body ih => exact .closure (ih clean) body

private theorem op_sound (op : Op) (heap : Heap) (ok : Fits heap.size val input)
    (hc : op.infer input = some out) :
    ∃ v, op.exec heap val = .ok v ∧ Fits heap.size v out := by
  cases ok <;> cases op <;> simp_all [Op.infer, Op.exec]
  all_goals first | assumption | subst out; exact Fits.num

private theorem path_sound (path : Path) (h : Heap) (ok : Fits h.size v input)
    (hc : inferPath input path = some out) :
    ∃ w, runPath h v path = .ok w ∧ Fits h.size w out := by
  induction path generalizing v input with
  | nil =>
    simp [inferPath] at hc
    exact ⟨v, rfl, hc ▸ ok⟩
  | cons op rest ih =>
    cases hOp : op.infer input with
    | none => simp [inferPath, hOp] at hc
    | some mid =>
      obtain ⟨u, hu, ut⟩ := op_sound op h ok hOp
      obtain ⟨w, hw, wt⟩ := ih ut (by simpa [inferPath, hOp] using hc)
      exact ⟨w, by simpa [runPath, hu] using hw, wt⟩

/-- All accepted expressions run without an operand or dangling-address fault.
    Their returned raw values retain this property when used by another accepted
    expression, including after any number of nested cell scopes. -/
theorem check_sound (e : Expr) (h : Heap) (ok : Fits h.size input inputTy)
    (hc : e.check h.size inputTy = some out) :
    ∃ v, e.eval h input = .ok v ∧ Fits h.size v out := by
  induction e generalizing h input inputTy out with
  | input =>
    simp [Expr.check] at hc
    exact ⟨input, rfl, hc ▸ ok⟩
  | lit n =>
    simp [Expr.check] at hc
    exact ⟨.num n, rfl, hc ▸ Fits.num⟩
  | pair a b ia ib =>
    cases ha : a.check h.size inputTy with
    | none => simp [Expr.check, ha] at hc
    | some ta =>
      cases hb : b.check h.size inputTy with
      | none => simp [Expr.check, ha, hb] at hc
      | some tb =>
        obtain ⟨x, hx, xt⟩ := ia h ok ha
        obtain ⟨y, hy, yt⟩ := ib h ok hb
        simp [Expr.check, ha, hb] at hc
        exact ⟨.pair x y, by simp [Expr.eval, hx, hy]; rfl, hc ▸ Fits.pair xt yt⟩
  | bind value body iv ib =>
    cases hv : value.check h.size inputTy with
    | none => simp [Expr.check, hv] at hc
    | some t =>
      obtain ⟨x, hx, xt⟩ := iv h ok hv
      obtain ⟨y, hy, yt⟩ := ib h (Fits.pair xt ok) (by simpa [Expr.check, hv] using hc)
      exact ⟨y, by simpa [Expr.eval, hx] using hy, yt⟩
  | apply op arg ih =>
    cases ha : arg.check h.size inputTy with
    | none => simp [Expr.check, ha] at hc
    | some t =>
      obtain ⟨x, hx, xt⟩ := ih h ok ha
      obtain ⟨y, hy, yt⟩ := op_sound op h xt (by simpa [Expr.check, ha] using hc)
      exact ⟨y, by simpa [Expr.eval, hx] using hy, yt⟩
  | thunk cap body ih =>
    cases ha : cap.check h.size inputTy with
    | none => simp [Expr.check, ha] at hc
    | some t =>
      cases hb : inferPath t body with
      | none => simp [Expr.check, ha, hb] at hc
      | some r =>
        obtain ⟨x, hx, xt⟩ := ih h ok ha
        simp [Expr.check, ha, hb] at hc
        exact ⟨.closure x body, by simp [Expr.eval, hx]; rfl, hc ▸ Fits.closure xt hb⟩
  | force arg ih =>
    cases ha : arg.check h.size inputTy with
    | none => simp [Expr.check, ha] at hc
    | some t =>
      obtain ⟨x, hx, xt⟩ := ih h ok ha
      cases xt with
      | num | ref | pair => simp [Expr.check, ha] at hc
      | closure env body =>
        simp [Expr.check, ha] at hc
        obtain ⟨y, hy, yt⟩ := path_sound _ h env body
        exact ⟨y, by simpa [Expr.eval, hx, Value.call] using hy, hc ▸ yt⟩
  | cell initial body ih =>
    cases hb : body.check (h.size + 1) (.pair (.ref h.size) inputTy) with
    | none => simp [Expr.check, hb] at hc
    | some t =>
      by_cases has : t.mentions h.size
      · simp [Expr.check, hb, has] at hc
      · have inner : Fits (h.push initial).size (.pair (.addr h.size) input)
              (.pair (.ref h.size) inputTy) := by
          simpa using Fits.pair (Fits.ref (Nat.lt_succ_self h.size)) ok.push
        obtain ⟨v, hv, vt⟩ := ih (h.push initial) inner (by simpa using hb)
        simp [Expr.check, hb, has] at hc
        exact ⟨v, hv, hc ▸ Fits.pop (by simpa using vt) (by simpa using has)⟩

/-- Runtime reachability through values. This relation ignores their types. -/
inductive Reaches (address : Nat) : Value → Prop where
  | addr : Reaches address (.addr address)
  | left : Reaches address a → Reaches address (.pair a b)
  | right : Reaches address b → Reaches address (.pair a b)
  | capture : Reaches address env → Reaches address (.closure env body)

theorem Fits.live (ok : Fits depth v ty) (p : Reaches address v) : address < depth := by
  induction ok with
  | num => cases p
  | ref h => cases p; exact h
  | pair _ _ ia ib => cases p with | left a => exact ia a | right b => exact ib b
  | closure _ _ ih => cases p with | capture c => exact ih c

/-- Even an address hidden several closures deep is live in the caller's heap. -/
theorem returned_addresses_live (e : Expr) (h : Heap) (ok : Fits h.size input inputTy)
    (typed : e.check h.size inputTy = some out) (ran : e.eval h input = .ok v)
    (reach : Reaches address v) : address < h.size := by
  obtain ⟨w, hw, wt⟩ := check_sound e h ok typed
  rw [ran] at hw
  cases hw
  exact wt.live reach

/-- Structural projections can be performed at capture time. A load observes
    the heap at call time and must stay in the body. -/
def Op.isField : Op → Bool
  | .first | .second => true
  | .load => false

/-- Select the environment directly from the prefix of projections in the body.
    This elaboration requires no programmer-supplied capture set. -/
def captureFields (env : Expr) : Path → Expr
  | [] => .thunk env []
  | op :: rest =>
    if op.isField then captureFields (.apply op env) rest else .thunk env (op :: rest)

private theorem field_heap_independent (op : Op) (field : op.isField)
    (first second : Heap) (v : Value) : op.exec first v = op.exec second v := by
  cases op <;> simp [Op.isField] at field <;> cases v <;> rfl

/-- Trimming preserves the exact result of a call, including a fault, on
    *any* later heap. No assumptions on the lifetime of the original environment
    or on the contents of the heap at call time enter this theorem. -/
theorem captureFields_preserves_call (body : Path) (earlier later : Heap) (env : Expr)
    (captured : env.eval earlier input = .ok v) (ok : Fits earlier.size v envTy)
    (checked : inferPath envTy body = some result) :
    ∃ closure, (captureFields env body).eval earlier input = .ok closure ∧
      closure.call later = runPath later v body := by
  induction body generalizing v env envTy with
  | nil =>
    exact ⟨.closure v [], by simp [captureFields, Expr.eval, captured]; rfl, rfl⟩
  | cons op rest ih =>
    by_cases field : op.isField
    · cases ht : op.infer envTy with
      | none => simp [inferPath, ht] at checked
      | some t =>
        obtain ⟨u, hu, ut⟩ := op_sound op earlier ok ht
        have project : (Expr.apply op env).eval earlier input = .ok u := by
          simpa [Expr.eval, captured] using hu
        obtain ⟨c, hc, hf⟩ := ih (.apply op env) project ut (by simpa [inferPath, ht] using checked)
        have late := (field_heap_independent op field later earlier v).trans hu
        exact ⟨c, by simpa [captureFields, field] using hc, by simpa [runPath, late] using hf⟩
    · exact ⟨.closure v (op :: rest),
        by simp [captureFields, field, Expr.eval, captured]; rfl, rfl⟩

namespace Examples

private def borrowed : Expr := .apply .first .input
private def delayedLoad : Expr := .thunk borrowed [.load]

/-- Create and call a borrowing thunk inside its owner's scope. -/
def localUse : Expr := .cell 41 (.force delayedLoad)
example : localUse.check 0 .num = some .num ∧ localUse.eval #[] (.num 0) = .ok (.num 41) :=
  ⟨rfl, rfl⟩

/-- A value projected out of an aggregate with a local capture can escape. -/
def projected : Expr := .cell 41 (.apply .second (.pair delayedLoad (.lit 7)))
example : projected.check 0 .num = some .num ∧ projected.eval #[] (.num 0) = .ok (.num 7) :=
  ⟨rfl, rfl⟩

/-- An outer reference stays usable after an inner cell is popped. -/
def outerLoan : Expr :=
  .cell 41 (.apply .load (.cell 7 (.apply .first (.apply .second .input))))
example : outerLoan.check 0 .num = some .num ∧ outerLoan.eval #[] (.num 0) = .ok (.num 41) :=
  ⟨rfl, rfl⟩

/-- The outer thunk holds a pair whose second field is a thunk with a local
    address. Forcing twice after scope exit dereferences that address. -/
def escapes : Expr := .cell 41 (.thunk (.pair (.lit 7) delayedLoad) [.second])
example : escapes.check 0 .num = none := rfl
example : (Expr.force (.force escapes)).eval #[] (.num 0) = .error (.dangling 0) := rfl

/-- A new cell at the same location makes the unchecked program silently read
    somebody else's value. Bounds checking the load succeeds. -/
def recycled : Expr :=
  .bind escapes (.cell 99 (.force (.force (.apply .first (.apply .second .input)))))
example : recycled.check 0 .num = none ∧ recycled.eval #[] (.num 0) = .ok (.num 99) :=
  ⟨rfl, rfl⟩

/-- The checker tracks the whole explicitly captured value. A body that only
    reads the first field still retains the second. Performing the projection
    before capture lets the result escape. The elaborator finds that field. -/
def wide : Expr := .cell 41 (.thunk (.pair (.lit 7) borrowed) [.first])
def narrow : Expr := .cell 41 (captureFields (.pair (.lit 7) borrowed) [.first])
example : wide.check 0 .num = none ∧ (Expr.force wide).eval #[] (.num 0) = .ok (.num 7) :=
  ⟨rfl, rfl⟩
example : (Expr.force narrow).check 0 .num = some .num ∧
    (Expr.force narrow).eval #[] (.num 0) = .ok (.num 7) := ⟨rfl, rfl⟩

end Examples

end Colang.Capture
