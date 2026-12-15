-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.MappedC.Bodies.Division
import Vive.Core.Native.MappedC.Bodies.Products

/-! Pair a local Reference transition with its C label. A missing
assignment can be certified when the source value can be computed
and the successor's invariant discards that result. -/
namespace Vive.Core.Native.MappedC.Bodies
open Vive.C.Mapped.Body (Block)

private instance (fn : IntFn) : Decidable (fn = .cast) :=
  decidable_of_iff (fn matches .cast) (by cases fn <;> simp)

inductive Local (s : Schema) (w : Context) (pc : Nat) (r : Row) : Instr → Block → Prop where
  | jump (at_ : w.next l r) : Local s w pc r (.jump l) (.jump (C.label l))
  | clear (at_ : w.next y (erase r dst)) : Local s w pc r (.step (.clear dst) y n) (.jump (C.label y))
  | drop (passive : Logical.forgettable t) (live : (dst,t) ∈ r) (at_ : w.next y (erase r dst)) :
      Local s w pc r (.step (.drop dst) y n) (.jump (C.label y))
  | move (live : (src,t) ∈ r) (room : w.valid dst t) (next : w.next y (emit (erase r src) dst t)) :
      Local s w pc r (.step (.move src dst) y n) (.assign dst (.value (.reg src)) (C.label y))
  | checked (input : CheckedInputs w.worker.vars r dst fn x z) (room : w.valid dst (.integer fn.dst))
      (yes : w.next y (emit r dst (.integer fn.dst))) (no : w.next n r)
      (cert : ScalarC.Certificate (integerHomes w.worker.vars) fn x z dst (C.label y) (C.label n) (some f)) :
      Local s w pc r (.step (.scalar dst (.integer fn x z)) y n) (.fragment f)
  | extract (checked : Products.Opens s w r ty src tag first ids y n b) :
      Local s w pc r (.step (.caseOf src tag ids false) y n) b
  | inject (arm : s.arm? ty tag = some (first,ids.map (Products.kind w))) (room : w.valid dst (.product ty))
      (live : ∀ i ∈ ids, (i,Products.kind w i) ∈ r) (target : w.next y (Products.injected s r dst ty tag ids)) :
      Local s w pc r (.step (.inject dst tag ids) y n) (.inject dst tag first ids (C.label y))
  | product (from_ : Products.Ready s w r name m) (target : w.next y (Products.after w name r m)) :
      Local s w pc r (.step (Products.source m) y n) (.product m (C.label y))
  | project {rev : List Nat} (live : (i,.product name) ∈ r) (inside : Products.memberType s (.product name) rev.reverse = some t)
      (room : w.valid dst t) (next : w.next y (emit r dst t)) :
      Local s w pc r (.step (.scalar dst (.project i ⟨false,rev⟩)) y n) (Products.projection i dst rev (C.label y))
  | divide (checked : Divides w pc r q m x y ok no f) :
      Local s w pc r (.step (.divmod q m x y) ok no) (.fragment f)
  | assign (a : Assignment w pc s r op) (valid : w.valid a.dst a.sort) (at_ : w.next y (emit r a.dst a.sort)) :
      Local s w pc r (.step op y n) (.assign a.dst a.rhs (C.label y))
  | discard (a : Assignment w pc s r op) (at_ : w.next y (erase r a.dst)) :
      Local s w pc r (.step op y n) (.jump (C.label y))
  | test (h : Decides r op test) (yes : w.next y r) (no : w.next n r) :
      Local s w pc r (.step op y n) (.branch test (C.label y) (C.label n))
  | folded (left : hasWord r x) (right : hasWord r z)
      (seen : ScalarC.Branches.decision w.words.get pc f x z = some dir)
      (at_ : w.next (if dir then y else n) r) :
      Local s w pc r (.step (.cmp f x z) y n) (.jump (C.label (if dir then y else n)))
  | get (a : Access s r src i) (dst_ : w.valid d (.host a.kind.type))
      (yes : w.next y (emit r d (.host a.kind.type))) (no : w.next n r) :
      Local s w pc r (.step (.host (.get d src i)) y n) (.get d src a.physical i (C.label y) (C.label n))
  | elided (a : Access s r src i) (dst_ : w.valid d (.host a.kind.type))
      (bound : w.bounds.get.pcs.contains pc) (yes : w.next y (emit r d (.host a.kind.type))) :
      Local s w pc r (.step (.host (.get d src i)) y n) (.assign d (.item src a.physical i) (C.label y))

private def assignment (w : Context) (a : Assignment w pc s r op) (y n : Nat) (b : Block) :
    Option (PLift (Local s w pc r (.step op y n) b)) :=
  if h : w.valid a.dst a.sort ∧ w.next y (emit r a.dst a.sort) ∧ b = .assign a.dst a.rhs (C.label y) then
    some ⟨h.2.2.symm ▸ .assign a h.1 h.2.1⟩
  else if h : w.next y (erase r a.dst) ∧ b = .jump (C.label y) then
    some ⟨h.2.symm ▸ .discard a h.1⟩
  else none

private def product (s : Schema) (w : Context) (pc : Nat) (r : Row) (m : Vive.C.Mapped.Body.ProductMove)
    (y n : Nat) (b : Block) : Option (PLift (Local s w pc r (.step (Products.source m) y n) b)) := do
  let .product name ← w.sort m.object | none
  if h : Products.Ready s w r name m ∧ w.next y (Products.after w name r m) ∧ b = .product m (C.label y) then
    some ⟨h.2.2.symm ▸ .product h.1 h.2.1⟩
  else none

private def divide (w : Context) (q m : Nat) (x y : Arg) (ok no : Nat) :
    (b : Block) → Option (PLift (Local s w pc r (.step (.divmod q m x y) ok no) b))
  | .fragment f => if h : Divides w pc r q m x y ok no f then some ⟨.divide h⟩ else none
  | _ => none

private def checked (w : Context) (y n : Nat) : (op : Op) → (b : Block) → Option (PLift (Local s w pc r (.step op y n) b))
  | .scalar d (.integer op x z),.fragment f => do
    if h : CheckedInputs w.worker.vars r d op x z ∧ w.valid d (.integer op.dst) ∧
        w.next y (emit r d (.integer op.dst)) ∧ w.next n r then
      let cert ← ScalarC.certify? (integerHomes w.worker.vars) op x z d (C.label y) (C.label n) (some f)
      return ⟨.checked h.1 h.2.1 h.2.2.1 h.2.2.2 cert⟩
    else none
  | _,_ => none

private def folded (w : Context) (y n : Nat) (b : Block) :
    (op : Op) → Option (PLift (Local s w pc r (.step op y n) b))
  | .cmp f x z =>
    if h : hasWord r x ∧ hasWord r z then
      match seen : ScalarC.Branches.decision w.words.get pc f x z with
      | none => none
      | some dir =>
        let dst := if dir then y else n
        if yes : w.next dst r ∧ Block.jump (C.label dst) = b then
          some ⟨yes.2 ▸ .folded h.1 h.2 seen yes.1⟩
        else none
    else none
  | _ => none

def local? (s : Schema) (w : Context) (pc : Nat) (r : Row) (b : Block) : (i : Instr) → Option (PLift (Local s w pc r i b))
  | .jump l =>
    if h : w.next l r ∧ b = .jump (C.label l) then some ⟨h.2.symm ▸ .jump h.1⟩ else none
  | .step (.move src dst) y _ => do
    let ⟨t,live⟩ ← typed r src
    if h : w.valid dst t ∧ w.next y (emit (erase r src) dst t) ∧ b = .assign dst (.value (.reg src)) (C.label y) then
      some ⟨h.2.2.symm ▸ .move live h.1 h.2.1⟩
    else none
  | .step (.caseOf src tag ids false) y n => do
    let .product ty ← w.sort src | none
    let (first,_) ← s.arm? ty tag
    if h : Products.Opens s w r ty src tag first ids y n b then some ⟨.extract h⟩ else none
  | .step (.inject dst tag ids) y _ => do
    let .product ty ← w.sort dst | none
    let first := match b with | .inject _ _ offset .. => offset | _ => 0
    if h : s.arm? ty tag = some (first,ids.map (Products.kind w)) ∧ w.valid dst (.product ty) ∧
        (∀ i ∈ ids, (i,Products.kind w i) ∈ r) ∧ w.next y (Products.injected s r dst ty tag ids) ∧
        b = .inject dst tag first ids (C.label y) then
      some ⟨h.2.2.2.2.symm ▸ .inject h.1 h.2.1 h.2.2.1 h.2.2.2.1⟩
    else none
  | .step (.pack dst fields) y n => product s w pc r ⟨true,dst,fields,0⟩ y n b
  | .step (.unpack src fields) y n => product s w pc r ⟨false,src,fields,0⟩ y n b
  | .step (.scalar dst (.project src ⟨false,rev⟩)) y _ => do
    let .product name ← w.sort src | none
    let t ← w.sort dst
    if h : (src,.product name) ∈ r ∧ Products.memberType s (.product name) rev.reverse = some t ∧ w.valid dst t ∧
        w.next y (emit r dst t) ∧ b = Products.projection src dst rev (C.label y) then
      some ⟨h.2.2.2.2.symm ▸ .project h.1 h.2.1 h.2.2.1 h.2.2.2.1⟩
    else none
  | .step (.divmod q m x y) yes no => divide w q m x y yes no b
  | .step (.clear d) y _ =>
    if h : w.next y (erase r d) ∧ b = .jump (C.label y) then some ⟨h.2.symm ▸ .clear h.1⟩ else none
  | .step (.drop d) y _ => do
    let ⟨t,live⟩ ← typed r d
    if h : t.forgettable ∧ w.next y (erase r d) ∧ b = .jump (C.label y) then
      some ⟨h.2.2.symm ▸ .drop h.1 live h.2.1⟩
    else none
  | .step (.host (.get d src i)) y n => do
    let a ← access? s r src i
    if h : w.valid d (.host a.kind.type) ∧ w.next y (emit r d (.host a.kind.type)) ∧ w.next n r ∧
        b = .get d src a.physical i (C.label y) (C.label n) then
      some ⟨h.2.2.2.symm ▸ .get a h.1 h.2.1 h.2.2.1⟩
    else if h : b = .assign d (.item src a.physical i) (C.label y) ∧ w.valid d (.host a.kind.type) ∧
        w.next y (emit r d (.host a.kind.type)) ∧ w.bounds.get.pcs.contains pc then
      some ⟨h.1.symm ▸ .elided a h.2.1 h.2.2.2 h.2.2.1⟩
    else none
  | .step op y n => do
    if b matches .fragment .. then return ← checked w y n op b
    if let some a := assignment? w pc b s r op then return ← assignment w a y n b
    if b matches .jump .. then return ← folded w y n b op
    let ⟨test,rule⟩ ← condition? r op
    if h : w.next y r ∧ w.next n r ∧ b = .branch test (C.label y) (C.label n) then
      some ⟨h.2.2.symm ▸ .test rule h.1 h.2.1⟩
    else none
  | _ => none

end Vive.Core.Native.MappedC.Bodies
