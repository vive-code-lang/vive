-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Optimize.Loops.Storage.Probe
import Vive.Core.ScalarInputs.Forwarding
import Vive.Analysis.Flow

namespace Vive.Core.Loops.Storage.Cursor

/-- These facts describe the original record and the two ways of reaching
    a link, through a masked directory head or a successful cell borrow. -/
inductive Word where
  | mask | heads | source | link | nonzero | index | present
  deriving DecidableEq

inductive Role where
  | root | maskRef | words | cells | word (kind : Word)
  deriving DecidableEq

abbrev Fact := Nat × Role
abbrev Row := List Fact

def Row.has (fs : Row) (i : Nat) (r : Role) := decide ((i,r) ∈ fs)

def Row.arg (fs : Row) (r : Word) : Arg → Bool
  | .reg i => fs.has i (.word r)
  | _ => false

def addition (fs : Row) (a b : Arg) : Option Word :=
  if fs.arg .mask a && b == .lit 1 then some .heads
  else if fs.arg .heads a && fs.arg .present b then some .source
  else none

def binary (fs : Row) (a b : Arg) : Bin → Option Word
  | .band => if fs.arg .mask a || fs.arg .mask b then some .source else none
  | .add => (addition fs a b).orElse fun _ => addition fs b a
  | .sub => if fs.arg .nonzero a && b == .lit 1 then some .index else none
  | _ => none

def field (s : Schema) (n : Nat) : Option Role :=
  if n == s.mask then some .maskRef else if n == s.words then some .words
  else if n == s.cells then some .cells else none

def issue (schema : Schema) (fs : Row) : Op → Bool → Option Fact
  | .borrow d src ⟨true,[n]⟩,_ => if fs.has src .root then (field schema n).map (d,·) else none
  | .scalar d (.project src ⟨true,[n]⟩),_ =>
      if fs.has src .root && n == schema.mask then some (d,.word .mask) else none
  | .scalar d (.project src ⟨true,[]⟩),_ =>
      if fs.has src .maskRef then some (d,.word .mask) else none
  | .bin fn d a b,_ => (binary fs a b fn).map fun k => (d,.word k)
  | .load d v i,true => if fs.has v .words && fs.arg .source i then some (d,.word .link) else none
  | .cmp .eq (.reg i) (.lit k),false | .cmp .eq (.lit k) (.reg i),false =>
      if k == 0 && fs.has i (.word .link) then some (i,.word .nonzero) else none
  | .borrowCell d v (.reg i),true =>
      if d != i && fs.has v .cells then some (i,.word .present) else none
  | _,_ => none

def transfer (s : Schema) (len : Nat) (fs : Row) (ok : Bool) (op : Op) :=
  let kept := (ScalarInputs.written ok op).elim [] fun ds => fs.filter fun a => !ds.contains a.1
  match issue s fs op ok with
  | some fact => if fact.1 < len then fact :: kept.filter (·.1 != fact.1) else kept
  | none => kept

def edges (p : CheckedProc) (q : Probe) (pc : Nat) (fs : Row) :=
  (p.code[pc]?).elim [] fun ins => ins.mapEdges fs (transfer q.schema p.decl.slots.length fs)

def solve (p : CheckedProc) (q : Probe) :=
  Analysis.forward p.code.size [(q.root,Role.root)] (fun fs other => fs.filter other.contains) (edges p q)

def reads (fs : Row) : Instr → Bool
  | .step (.load _ v i) .. => fs.has v .words && fs.arg .source i
  | _ => false

def borrows (fs : Row) : Instr → Bool
  | .step (.borrowCell _ v i) .. => fs.has v .cells && fs.arg .index i
  | _ => false

def checked (p : CheckedProc) (q : Probe) (links : Bool) :=
  (solve p q).any fun rows =>
    ((rows[q.metadata]?).join.any fun fs => (p.code[q.metadata]?).any (reads fs)) &&
    (!links || ((rows[q.cell]?).join.any fun fs => (p.code[q.cell]?).any (borrows fs)))


/-- The directory bound and the origin of the linked index are separate
    conclusions of one analysis. A missing index fact still permits the
    directory guard. Neither conclusion asserts cell occupancy. -/
def certify? (p : CheckedProc) (q : Probe) : Option {index : Bool // checked p q index} :=
  match found : solve p q with
  | none => none
  | some rows =>
    if good : (rows[q.metadata]?).join.any fun fs => (p.code[q.metadata]?).any (reads fs) then
      let link := (rows[q.cell]?).join.any fun fs => (p.code[q.cell]?).any (borrows fs)
      some ⟨link,by simp only [checked,found,Option.any_some,good,Bool.true_and]; simp [link]⟩
    else none

end Vive.Core.Loops.Storage.Cursor
