-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Analysis.Premises
import Vive.Compiler.Correspondence.ResidentEdit.Cursor
import Vive.Compiler.Correspondence.ResidentEdit.Cell
import Vive.Compiler.Correspondence.ResidentEdit.Fixed
import Vive.Compiler.Correspondence.ResidentEdit.View

/-! Follow the generated wrapper's actual preflight and writeback.
    Every symbol denotes a value of the original request or answer. -/
namespace Vive.Compiler.Correspondence.ResidentEdit
open Core Reference Library
open Analysis.Premises (construct?)
variable {b : Case} {s : Frame}

private theorem atom (u : Given b) (o : Atom) (h : s[i]? = some (.object o)) :
    liveAt (u.env.slots s) i = .ok (u.env.object o) := u.env.live h rfl

private theorem number (u : Given b) (pos : Arg) (n : Word) (h : s.number? pos = some (.ref n)) :
    readArg (u.env.slots s) pos = .ok (u.x.number n) := u.env.arg h

private theorem dropLoan (slot : liveAt slots i = .ok (.reference v)) :
    runOp p slots m (.drop i) = .ok ⟨true,slots.set! i none,m⟩ := by
  simp [runOp,slot,release,bind,Except.bind,pure,Except.pure]

private theorem project (slot : liveAt slots src = .ok (.reference v)) :
    runOp p slots m (.scalar d (.project src ⟨true,[]⟩)) = .ok ⟨true,slots.set! d (some v),m⟩ := by
  simp [runOp,scalarResult,readPlace,readRoot,readFields,slot,bind,Except.bind,pure,Except.pure]

private def Kind.length : Kind → Nat | .array n => n | _ => 0

/-- An exchange at the last resident declines. Both outcomes reach the same
    symbolic frame when the two continuations coincide. -/
def Case.exchanged? (b : Case) (op : Op) (s : Frame) (m : Nat) :
    Option { out : Frame // ∀ u : Given b, ∃ ok, runOp u.x.policy (u.env.slots s) (u.env.memory m) op =
      .ok ⟨ok,u.env.slots out,u.env.memory m⟩ } := do
  let .exchange src pos d := op | none
  if h : b.kind = .array b.kind.length ∧ b.present = true ∧ s.number? pos = some (.ref .index) then
    if e : s[src]? = some (.object .front) ∧ s[d]? = some (.object .last) then
      return ⟨(s.set! src (.object .parked)).set! d (.object .old),fun u => by
        rw [Adapter.Env.put,Adapter.Env.put]
        exact u.park h.1 h.2.1 (atom u .front e.1) (number u pos .index h.2.2) (atom u .last e.2)⟩
    else if e : s[src]? = some (.object .parked) ∧ s[d]? = some (.object .item) then
      return ⟨(s.set! src (.object .restored)).set! d (.object .tail),fun u => by
        rw [Adapter.Env.put,Adapter.Env.put]
        exact u.restore (atom u .parked e.1) (number u pos .index h.2.2) (atom u .item e.2)⟩
  none

@[macro_inline] private def writeOne (b : Case) (s : Frame) (m : Nat) {op : Op} (ok : Bool) (i : Nat) (x : Cell)
    (sound : ∀ u : Given b, runOp u.env.policy (u.env.slots s) (u.env.memory m) op =
      .ok ⟨ok,if ok then (u.env.slots s).set! i (u.env.value x) else u.env.slots s,u.env.memory m⟩) :
    Adapter.Effect (world b) op s m :=
  ⟨ok,if ok then s.set! i x else s,m,fun u => by
    dsimp only [world]
    rw [sound u]
    cases ok <;> simp only [Bool.false_eq_true,↓reduceIte,Adapter.Env.put]⟩

@[macro_inline] private def writeTwo (b : Case) (s : Frame) (m : Nat) {op : Op} (ok : Bool)
    (i : Nat) (x : Cell) (j : Nat) (y : Cell)
    (sound : ∀ u : Given b, runOp u.env.policy (u.env.slots s) (u.env.memory m) op =
      .ok ⟨ok,if ok then ((u.env.slots s).set! i (u.env.value x)).set! j (u.env.value y)
        else u.env.slots s,u.env.memory m⟩) :
    Adapter.Effect (world b) op s m :=
  ⟨ok,if ok then (s.set! i x).set! j y else s,m,fun u => by
    dsimp only [world]
    rw [sound u]
    cases ok <;> simp only [Bool.false_eq_true,↓reduceIte,Adapter.Env.put]⟩

private def primitive (b : Case) (op : Op) (s : Frame) (m : Nat) : Option (Adapter.Effect (world b) op s m) :=
  match op with
  | .len d src =>
    construct? (fun kind slot => writeOne b s m true d (.word (.ref .size))
      fun u => u.length kind (atom u .owner slot))
  | .compactOpen d src pos =>
    construct? (fun kind ok slot idx => writeTwo b s m true src .vacant d (.object .opened)
      fun u => u.start kind ok (atom u .owner slot) (number u pos b.kind.position idx))
  | .compactNext c d =>
    construct? (fun kind ok slot => writeTwo b s m true c (.object .taken) d (.object .old)
      fun u => u.take kind ok (atom u .opened slot))
  | .compactKeep c src =>
    construct? (fun slot item => writeTwo b s m true c (.object .kept) src .vacant
      fun u => u.keep (atom u .taken slot) (atom u .item item))
  | .compactClose d c =>
    construct? (fun kind ok slot => writeTwo b s m true c .vacant d (.object .updated)
      fun u => u.close kind ok (atom u .kept slot))
  | .cellStorage d src narrow =>
    let tag := if narrow then Atom.updated else .owner
    construct? (fun kind ok slot => writeTwo b s m true src .vacant d (.object tag)
      fun u => u.storage (narrow := narrow) kind ok (atom u tag slot))
  | .take src d =>
    construct? (fun kind ok slot => writeTwo b s m true src (.object .vacant) d (.object .old)
      fun u => u.takeSingle kind ok (atom u .owner slot))
  | .put d src =>
    construct? (fun kind ok slot item => writeTwo b s m true src .vacant d (.object .updated)
      fun u => u.putSingle kind ok (atom u .vacant slot) (atom u .item item))
  | .stake src pos d =>
    construct? (fun kind slot idx => writeTwo b s m b.present src (.object .vacant) d (.object .old)
      fun u => u.remove kind (atom u .owner slot) (number u pos .index idx))
  | .sput src pos d =>
    construct? (fun kind ok slot idx item => writeTwo b s m true d .vacant src (.object .updated)
      fun u => u.insert kind ok (atom u .vacant slot) (number u pos .index idx) (atom u .item item))
  | .object (.openPrefix d src count) =>
    construct? (fun (_ : b.kind = .array count) slot => writeTwo b s m true src .vacant d (.object .owner)
      fun u => Given.openFixed (n := count) (atom u .owner slot))
  | .object (.popPrefix src d) =>
    construct? (fun (kind : b.kind = .array b.kind.length) ok slot => writeTwo b s m true src (.object .front) d (.object .last)
      fun u => u.popFixed kind ok (atom u .owner slot))
  | .object (.pushPrefix d src count) =>
    construct? (fun (kind : b.kind = .array count) ok slot item => writeTwo b s m true src .vacant d (.object .updated)
      fun u => u.pushFixed kind ok (atom u .restored slot) (atom u .tail item))
  | .object (.closePrefix d src count) =>
    construct? (fun (kind : b.kind = .array count) slot => writeTwo b s m true src .vacant d (.object .updated)
      fun u => u.closeFixed kind (atom u .updated slot))
  | .borrowCell d src pos =>
    construct? (fun (kind : b.kind = .array b.kind.length) slot idx => writeOne b s m b.present d (.object .loan)
      fun u => u.get kind (atom u .owner slot) (number u pos .index idx))
  | .exchange src pos d =>
    construct? (fun (kind : b.kind = .array b.kind.length) ok slot idx item => writeTwo b s m true src (.object .updated) d (.object .old)
      fun u => u.swap kind ok (atom u .owner slot) (number u pos .index idx) (atom u .item item))
  | .scalar d (.project src ⟨true,[]⟩) =>
    construct? (fun slot => writeOne b s m true d (.object .old) fun u => project (atom u .loan slot))
  | .object (.read d src pos fmt) =>
    if phase : m = 0 then
      phase.symm ▸ construct? (fun (kind : b.kind = .view fmt) slot idx =>
        writeOne b s 0 b.present d (.object .old)
          fun u => u.read kind (atom u .owner slot) (number u pos .index idx))
    else none
  | .object (.write d pos src fmt) =>
    if h : m = 1 ∧ b.kind = .view fmt ∧ b.present = true ∧ s[d]? = some (.object .owner) ∧ s.number? pos = some (.ref .index) ∧ s[src]? = some (.object .item) then
      some ⟨true,s,2,fun u => by
        obtain ⟨phase,kind,ok,slot,idx,item⟩ := h
        subst m
        dsimp only [world]
        rw [show u.env.memory 1 = u.y.mem from rfl,u.write kind ok (atom u .owner slot) (number u pos .index idx) (atom u .item item)]⟩
    else none
  | .drop i =>
    if slot : s[i]? = some (.object .loan) then
      some (writeOne b s m true i .vacant fun u => dropLoan (atom u .loan slot))
    else match kind : b.kind with
      | .view fmt =>
        if h : m = 2 ∧ s[i]? = some (.object .item) then
          some ⟨true,s.set! i .vacant,3,fun u => by
            obtain ⟨rfl,slot⟩ := h
            dsimp only [world]
            rw [u.drop kind (atom u .item slot),Adapter.Env.put]
            rfl⟩
        else none
      | _ => none
  | _ => none

private def compare (b : Case) (f : IR.Cmp) (a c : Number) : Option (Adapter.Comparison (world b) f a c) :=
  match f,a,c with
  | .lt,.ref .index,.ref .size =>
    if h : b.kind.dense then some ⟨b.present,fun u => u.guard_ h⟩ else none
  | .lt,.ref .index,.lit n =>
    if h : b.kind = .array n.toNat then some ⟨b.present,fun u => u.fixedGuard h⟩
    else if h : b.kind = .cell ∧ n = 1 then
      some ⟨b.present,fun u => by rw [h.2]; exact u.cellGuard h.1⟩
    else none
  | _,_,_ => none

private def calculate (b : Case) (f : IR.Bin) (a c : Number) : Option (Adapter.Calculation (world b) f a c) :=
  match f,a,c with
  | .add,.ref .first,.ref .index => some ⟨.ref .absolute,fun _ => rfl⟩
  | _,_,_ => none

def Case.reader (b : Case) (p : Checked) : Adapter.Reader (world b) p :=
  {primitive := primitive b,compare := compare b,calculate := calculate b}

end Vive.Compiler.Correspondence.ResidentEdit
