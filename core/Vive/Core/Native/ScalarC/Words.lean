-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Scalar.WordExpressions
import Vive.Core.Native.ScalarC.Layout
import Vive.Core.Native.ScalarC.Branches
import Vive.Core.LowWord.Rules

/-! The allowed C expressions for computations on unsigned words. -/

namespace Vive.Core.Native.ScalarC.Workers
open Vive.C.Scalar

export Vive.C.Scalar.WordExpressions (masked wordBinary compare small shift32)

abbrev WordArg (w : Worker) (a : Arg) := ArgType w IntDomain.word.rep a

def selection (cmp : Cmp) (x y t f : Arg) (l r yes no : Expr) : Expr :=
  if StoredWord.selectsMin cmp x y t f then .wordExtreme false l r
  else if StoredWord.selectsMin cmp x y f t then .wordExtreme true l r
  else .wordSelect (compare cmp l r) yes no

inductive Formula where
  | word (arg : Arg)
  | zeros (side : BitEnd) (x : Arg)
  | binary (f : Bin) (a b : Arg)
  | select (f : Cmp) (x y t n : Arg)

def Formula.source (dst : Nat) : Formula → Op
  | .word x => .set dst x
  | .zeros side x => .countZeros side dst x
  | .binary f a b => .bin f dst a b
  | .select cmp x y t n => .select cmp dst x y t n

def Formula.args : Formula → List Arg
  | .word x | .zeros _ x => [x]
  | .binary _ a b => [a,b]
  | .select _ x y t n => [x,y,t,n]

def Formula.targetAt (homes : Homes) : Formula → Option Expr
  | .word x => homes.arg x
  | .zeros side (.lit n) => some (.literal .u64 (side.count n).toNat)
  | .zeros side (.reg i) => (homes.arg (.reg i)).map (.wordCount (.full side))
  | .binary f a b => do return wordBinary f (← homes.arg a) (← homes.arg b)
  | .select cmp x y t n => do
    return selection cmp x y t n (← homes.arg x) (← homes.arg y) (← homes.arg t) (← homes.arg n)

abbrev Formula.target (w : Worker) := Formula.targetAt (layout w)

abbrev Formula.typed (w : Worker) (f : Formula) := ∀ arg ∈ f.args, WordArg w arg

/-- The per-instruction bounds come from a verified forward analysis. Delay
    the analysis unless a source form needs a narrower implementation. -/
abbrev Bounds (q : CheckedProc) := Thunk (StoredWord.Plan q)

def bounds (q : CheckedProc) : Bounds q := Thunk.mk fun _ => StoredWord.analyze q true

def fits32 (plan : StoredWord.Plan q) (pc : Nat) (a : Arg) : Bool :=
  (plan.upper? pc a).any (· < 2^32)

def Formula.mask32At (homes : Homes) : Formula → Option Expr
  | .binary .band x y => do
    guard (LowWord.smallMask x || LowWord.smallMask y)
    return .binary .band (small (← homes.arg x)) (small (← homes.arg y))
  | _ => none

abbrev Formula.mask32 (w : Worker) := Formula.mask32At (layout w)

def clippedLimit (x : Expr) : Expr :=
  let word := Expr.cast .u64 x
  let zero := Expr.literal .int 0
  let high := Expr.binary .shr word (.literal .int 32)
  -- Saturate at the lane width if the upper bits are set.
  .binary .bor word (.binary .sub zero (.binary .ne high zero))

def choice32 (extreme bounded : Bool) (op : Cmp) (x y yes no : Expr) : Expr :=
  let test := compare op (small x) (small y)
  let k := Expr.wordSelect test yes no
  if bounded then
    if extreme then .cond test (small yes) (small no) else small k
  else k

def Formula.narrowWith (f : Formula) (upper : Arg → Option Nat) (homes : Homes)
    (wideChoice := false) : Option Expr := do
  let fits := fun a => (upper a).any (· < 2^32)
  let read := homes.arg
  match f with
  | .zeros side arg =>
    guard (fits arg)
    return .wordCount (.from32 side) (← read arg)
  | .binary op x y =>
    if LowWord.bitwise32 fits op x y then
      return wordBinary op (small (← read x)) (small (← read y))
    match op, y with
    | .shr, .lit k =>
      guard (fits x)
      return shift32 (← read x) k
    | .shr, .reg i =>
      guard (fits x && (upper (.reg i)).any (· < 32))
      return .binary .shr (small (← read x)) (small (← read (.reg i)))
    | _,_ => none
  | .select cmp x y yes no =>
    let extreme := StoredWord.selectsMin cmp x y yes no || StoredWord.selectsMin cmp x y no yes
    let lhs ← read x
    let rhs ← read y
    let a ← read yes
    let b ← read no
    let bounded := !wideChoice && (fits yes && fits no)
    if fits x && fits y then return choice32 extreme bounded cmp lhs rhs a b
    if cmp == .lt && fits y then return choice32 false bounded cmp (clippedLimit lhs) rhs a b
    if cmp == .lt && (upper x).any (· < 2^32 - 1) then
      return choice32 false bounded cmp lhs (clippedLimit rhs) a b
    none
  | _ => none

abbrev Formula.narrowAt (f : Formula) (plan : StoredWord.Plan q) (pc : Nat) (homes : Homes)
    (wideChoice := false) := f.narrowWith (plan.upper? pc) homes wideChoice

abbrev Formula.narrow (f : Formula) (plan : StoredWord.Plan q) (pc : Nat) (w : Worker) :=
  f.narrowAt plan pc (layout w)

def blend (cmp : Cmp) (a b : Expr) (yes no : UInt64) : Expr :=
  let test := Expr.cast .u64 (compare cmp a b)
  let mask := Expr.binary .sub (.literal .u64 0) test
  let bits := Expr.binary .band mask (.literal .u64 (yes ^^^ no).toNat)
  .binary .xor (.literal .u64 no.toNat) bits

def Formula.expandedAt (homes : Homes) : Formula → Option Expr
  | .binary .mul x y => do return WordProduct.low (WordProduct.full (← homes.arg x) (← homes.arg y))
  | .select cmp x y (.lit a) (.lit b) => do return blend cmp (← homes.arg x) (← homes.arg y) a b
  | _ => none

inductive Rendered (q : CheckedProc) (pc : Nat) (wide raw : Homes) (form : Formula) (e : Expr) : Prop where
  | ordinary (eq : form.targetAt wide = some e)
  | expanded (eq : form.expandedAt wide = some e)
  | masked (eq : form.mask32At raw = some e)
  | narrow (plan : StoredWord.Plan q) (eq : form.narrowAt plan pc raw wideChoice = some e)

abbrev Target (q : CheckedProc) (pc : Nat) (w : Worker) := Rendered q pc (layout w) (layout w)

def assignment (dst : Variable) (x : Expr) (yes : Nat) : Block :=
  .transfer ⟨[],[.assign (.outer dst.place) x],C.label yes⟩

def shortTestAt (x y : Expr) (n : UInt64) (other : Expr) : Expr :=
  let k := Expr.literal .u64 n.toNat
  .cond (.binary .eq y k) (.binary .lt x k) other

def shortTest (x y : Expr) :=
  shortTestAt x y 2 (shortTestAt x y 1 (.binary .lt x y))

def branchTest (cmp : Cmp) (x y : Expr) (short : Bool) :=
  if short && cmp == .lt then shortTest x y else compare cmp x y

def branching (cmp : Cmp) (x y : Expr) (yes no : Nat) (short := false) : Block :=
  .transfer ⟨[],[.branch (branchTest cmp x y short) (C.label yes)],C.label no⟩

def jump (pc : Nat) : Block := .transfer ⟨[],[],C.label pc⟩

def decided (plan : Bounds q) (pc : Nat) (cmp : Cmp) (x y : Arg) (yes no : Nat) : Option Nat :=
  if yes = no then some yes
  else if x = y then some (if cmp.eval 0 0 then yes else no)
  else (Branches.decision plan.get pc cmp x y).map fun flag => if flag then yes else no

inductive Branch (q : CheckedProc) (pc : Nat) (homes : Homes) (pcs : List Nat) (cmp : Cmp)
    (x y : Arg) (yes no : Nat) : Block → Prop where
  | test (short : Bool) (left : homes.arg x = some l) (right : homes.arg y = some r)
      (first : yes ∈ pcs) (second : no ∈ pcs) : Branch q pc homes pcs cmp x y yes no (branching cmp l r yes no short)
  | decided (plan : Bounds q) (folded : decided plan pc cmp x y yes no = some target)
      (next : target ∈ pcs) : Branch q pc homes pcs cmp x y yes no (jump target)

inductive WordRule (q : CheckedProc) (pc : Nat) (w : Worker) (pcs : List Nat) : Instr → Block → Prop where
  | assign {formula : Formula} (typed : formula.typed w) (target : Target q pc w formula expr)
      (var : binding w dst = some out) (ty : out.ty = .u64) (next : yes ∈ pcs) :
      WordRule q pc w pcs (.step (Formula.source dst formula) yes no) (assignment out expr yes)
  | branch (lhs : WordArg w x) (rhs : WordArg w y) (control : Branch q pc (layout w) pcs cmp x y yes no b) :
      WordRule q pc w pcs (.step (.cmp cmp x y) yes no) b

def assigned : Block → Option Expr
  | .transfer ⟨_,[.assign _ expr],_⟩ => some expr
  | _ => none

def checkTarget (plan : Bounds q) (pc : Nat) (wide raw : Homes) (form : Formula) (expr : Expr) :
    Option (PLift (Rendered q pc wide raw form expr)) :=
  if same : form.targetAt wide = some expr then some ⟨.ordinary same⟩
  else if wideForm : form.expandedAt wide = some expr then some ⟨.expanded wideForm⟩
  else if mask : form.mask32At raw = some expr then some ⟨.masked mask⟩
  -- A narrow test can keep both choices wide even when this reader has tighter bounds.
  else if narrowed : form.narrowAt plan.get pc raw (expr matches .wordSelect ..) = some expr then
    some ⟨.narrow plan.get narrowed⟩
  else none

private def checkAssign (plan : Bounds q) (pc : Nat) {w : Worker} (vars : Bindings w)
    (pcs : List Nat) [DecidablePred (· ∈ pcs)] (dst : Nat) (form : Formula) (b : Block) (yes no : Nat) :
    Option (PLift (WordRule q pc w pcs (.step (form.source dst) yes no) b)) :=
  letI := vars.argType
  do
    let expr ← assigned b
    let ⟨out,var⟩ ← vars.read dst
    if h : form.typed w ∧ out.ty = .u64 ∧ yes ∈ pcs ∧ assignment out expr yes = b then
      let target ← checkTarget plan pc vars.homes vars.homes form expr
      have rendered : Target q pc w form expr := by simpa only [vars.homes_eq] using target.down
      return ⟨h.2.2.2 ▸ WordRule.assign h.1 rendered var h.2.1 h.2.2.1⟩
    else none

def checkBranch (plan : Bounds q) (pc : Nat) (homes : Homes) (pcs : List Nat) [DecidablePred (· ∈ pcs)] (cmp : Cmp)
    (x y : Arg) (yes no : Nat) (b : Block) : Option (PLift (Branch q pc homes pcs cmp x y yes no b)) := do
  match l : homes.arg x, r : homes.arg y with
  | some a,some c =>
    let short := b matches .transfer ⟨_,[.branch (.cond ..) _],_⟩
    if h : yes ∈ pcs ∧ no ∈ pcs ∧ branching cmp a c yes no short = b then
      return ⟨h.2.2 ▸ Branch.test short l r h.1 h.2.1⟩
  | _,_ => pure ()
  match found : decided plan pc cmp x y yes no with
  | none => none
  | some target =>
    if same : target ∈ pcs ∧ jump target = b then return ⟨same.2 ▸ Branch.decided plan found same.1⟩
    none

structure Write (op : Op) where
  dst : Nat
  formula : Formula
  same : formula.source dst = op

def writes : (op : Op) → Option (Write op)
  | .set dst x => some ⟨dst,.word x,rfl⟩
  | .countZeros side dst x => some ⟨dst,.zeros side x,rfl⟩
  | .bin op dst x y => some ⟨dst,.binary op x y,rfl⟩
  | .select f dst x y t n => some ⟨dst,.select f x y t n,rfl⟩
  | _ => none

def checkWord (plan : Bounds q) (pc : Nat) {w : Worker} (vars : Bindings w) (pcs : List Nat) [DecidablePred (· ∈ pcs)]
    (i : Instr) (b : Block) : Option (PLift (WordRule q pc w pcs i b)) :=
  letI := vars.argType
  match i with
  | .step (.cmp f x y) yes no =>
    if h : WordArg w x ∧ WordArg w y then
      (checkBranch plan pc vars.homes pcs f x y yes no b).map fun proof =>
        ⟨.branch h.1 h.2 (vars.homes_eq ▸ proof.down)⟩
    else none
  | .step op yes no => do
    let ⟨dst,formula,same⟩ ← writes op
    let checked ← checkAssign plan pc vars pcs dst formula b yes no
    return ⟨same ▸ checked.down⟩
  | _ => none

end Vive.Core.Native.ScalarC.Workers
