-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.ResidentEdit.Cursor
import Vive.Compiler.Correspondence.ResidentEdit.Cell
import Vive.Compiler.Correspondence.ResidentEdit.Table
import Vive.Compiler.Correspondence.ResidentEdit.View

/-! Follow the generated wrapper's actual preflight and writeback.
    Every symbol denotes a value of the original request or answer. -/
namespace Vive.Compiler.Correspondence.ResidentEdit
open Core Reference Library
variable {b : Case} {s : Frame}

private theorem atom (u : Given b) (h : s[i]? = some (.object o)) :
    liveAt (u.env.slots s) i = .ok (u.env.object o) := u.env.live h rfl

private theorem number (u : Given b) (h : s.number? pos = some (.ref n)) :
    readArg (u.env.slots s) pos = .ok (u.x.number n) := u.env.arg h

private theorem dropLoan (slot : liveAt slots i = .ok (.reference v)) :
    runOp p slots m (.drop i) = .ok ⟨true,slots.set! i none,m⟩ := by
  simp [runOp,slot,release,bind,Except.bind,pure,Except.pure]

private theorem project (slot : liveAt slots src = .ok (.reference v)) :
    runOp p slots m (.scalar d (.project src ⟨true,[]⟩)) = .ok ⟨true,slots.set! d (some v),m⟩ := by
  simp [runOp,scalarResult,readPlace,readRoot,readFields,slot,bind,Except.bind,pure,Except.pure]

private def primitive (b : Case) (op : Op) (s : Frame) (m : Nat) : Option (Adapter.Effect (world b) op s m) :=
  match op with
  | .len d src =>
    if h : b.kind = .buffer ∧ s[src]? = some (.object .owner) then
      some ⟨true,s.set! d (.word (.ref .size)),m,fun u => by
        obtain ⟨kind,slot⟩ := h
        dsimp only [world]
        rw [u.length kind (atom u slot)]
        simp only [Adapter.Env.put] <;> rfl⟩
    else none
  | .compactOpen d src pos =>
    if h : b.kind.dense ∧ b.present = true ∧ s[src]? = some (.object .owner) ∧ s.number? pos = some (.ref b.kind.position) then
      some ⟨true,(s.set! src .vacant).set! d (.object .opened),m,fun u => by
        obtain ⟨kind,ok,slot,idx⟩ := h
        dsimp only [world]
        rw [u.start kind ok (atom u slot) (number u idx)]
        simp only [Adapter.Env.put] <;> rfl⟩
    else none
  | .compactNext c d =>
    if h : b.kind.dense ∧ b.present = true ∧ s[c]? = some (.object .opened) then
      some ⟨true,(s.set! c (.object .taken)).set! d (.object .old),m,fun u => by
        obtain ⟨kind,ok,slot⟩ := h
        dsimp only [world]
        rw [u.take kind ok (atom u slot)]
        simp only [Adapter.Env.put] <;> rfl⟩
    else none
  | .compactKeep c src =>
    if h : s[c]? = some (.object .taken) ∧ s[src]? = some (.object .item) then
      some ⟨true,(s.set! c (.object .kept)).set! src .vacant,m,fun u => by
        obtain ⟨slot,item⟩ := h
        dsimp only [world]
        rw [u.keep (atom u slot) (atom u item)]
        simp only [Adapter.Env.put] <;> rfl⟩
    else none
  | .compactClose d c =>
    if h : b.kind.dense ∧ b.present = true ∧ s[c]? = some (.object .kept) then
      some ⟨true,(s.set! c .vacant).set! d (.object .updated),m,fun u => by
        obtain ⟨kind,ok,slot⟩ := h
        dsimp only [world]
        rw [u.close kind ok (atom u slot)]
        simp only [Adapter.Env.put] <;> rfl⟩
    else none
  | .cellStorage d src narrow =>
    let tag := if narrow then Atom.updated else .owner
    if h : b.kind = .cell ∧ b.present = true ∧ s[src]? = some (.object tag) then
      some ⟨true,(s.set! src .vacant).set! d (.object tag),m,fun u => by
        obtain ⟨kind,ok,slot⟩ := h
        dsimp only [world]
        rw [u.storage kind ok (atom u slot)]
        simp only [Adapter.Env.put] <;> rfl⟩
    else none
  | .take src d =>
    if h : b.kind = .cell ∧ b.present = true ∧ s[src]? = some (.object .owner) then
      some ⟨true,(s.set! src (.object .vacant)).set! d (.object .old),m,fun u => by
        obtain ⟨kind,ok,slot⟩ := h
        dsimp only [world]
        rw [u.takeSingle kind ok (atom u slot)]
        simp only [Adapter.Env.put] <;> rfl⟩
    else none
  | .put d src =>
    if h : b.kind = .cell ∧ b.present = true ∧ s[d]? = some (.object .vacant) ∧ s[src]? = some (.object .item) then
      some ⟨true,(s.set! src .vacant).set! d (.object .updated),m,fun u => by
        obtain ⟨kind,ok,slot,item⟩ := h
        dsimp only [world]
        rw [u.putSingle kind ok (atom u slot) (atom u item)]
        simp only [Adapter.Env.put] <;> rfl⟩
    else none
  | .stake src pos d =>
    if h : b.kind = .sparse ∧ s[src]? = some (.object .owner) ∧ s.number? pos = some (.ref .index) then
      some ⟨b.present,if b.present then (s.set! src (.object .vacant)).set! d (.object .old) else s,m,fun u => by
        obtain ⟨kind,slot,idx⟩ := h
        dsimp only [world]
        rw [u.remove kind (atom u slot) (number u idx)]
        by_cases present : b.present = true <;> simp only [present,↓reduceIte,Adapter.Env.put] <;> rfl⟩
    else none
  | .sput src pos d =>
    if h : b.kind = .sparse ∧ b.present = true ∧ s[src]? = some (.object .vacant) ∧ s.number? pos = some (.ref .index) ∧ s[d]? = some (.object .item) then
      some ⟨true,(s.set! d .vacant).set! src (.object .updated),m,fun u => by
        obtain ⟨kind,ok,slot,idx,item⟩ := h
        dsimp only [world]
        rw [u.insert kind ok (atom u slot) (number u idx) (atom u item)]
        simp only [Adapter.Env.put] <;> rfl⟩
    else none
  | .borrowCell d src pos =>
    if h : b.kind = .array ∧ s[src]? = some (.object .owner) ∧ s.number? pos = some (.ref .index) then
      some ⟨b.present,if b.present then s.set! d (.object .loan) else s,m,fun u => by
        obtain ⟨kind,slot,idx⟩ := h
        dsimp only [world]
        rw [u.get kind (atom u slot) (number u idx)]
        by_cases present : b.present = true <;> simp only [present,↓reduceIte,Adapter.Env.put] <;> rfl⟩
    else none
  | .exchange src pos d =>
    if h : b.kind = .array ∧ b.present = true ∧ s[src]? = some (.object .owner) ∧ s.number? pos = some (.ref .index) ∧ s[d]? = some (.object .item) then
      some ⟨true,(s.set! src (.object .updated)).set! d (.object .old),m,fun u => by
        obtain ⟨kind,ok,slot,idx,item⟩ := h
        dsimp only [world]
        rw [u.swap kind ok (atom u slot) (number u idx) (atom u item)]
        simp only [Adapter.Env.put] <;> rfl⟩
    else none
  | .scalar d (.project src ⟨true,[]⟩) =>
    if slot : s[src]? = some (.object .loan) then
      some ⟨true,s.set! d (.object .old),m,fun u => by
        dsimp only [world]
        rw [project (atom u slot)]
        simp only [Adapter.Env.put] <;> rfl⟩
    else none
  | .object (.read d src pos fmt) =>
    if h : m = 0 ∧ b.kind = .view fmt ∧ s[src]? = some (.object .owner) ∧ s.number? pos = some (.ref .index) then
      some ⟨b.present,if b.present then s.set! d (.object .old) else s,0,fun u => by
        obtain ⟨phase,kind,slot,idx⟩ := h
        subst m
        dsimp only [world]
        rw [show u.env.memory 0 = u.x.mem from rfl,u.read kind (atom u slot) (number u idx)]
        by_cases present : b.present = true <;> simp only [present,↓reduceIte,Adapter.Env.put] <;> rfl⟩
    else none
  | .object (.write d pos src fmt) =>
    if h : m = 1 ∧ b.kind = .view fmt ∧ b.present = true ∧ s[d]? = some (.object .owner) ∧ s.number? pos = some (.ref .index) ∧ s[src]? = some (.object .item) then
      some ⟨true,s,2,fun u => by
        obtain ⟨phase,kind,ok,slot,idx,item⟩ := h
        subst m
        dsimp only [world]
        rw [show u.env.memory 1 = u.y.mem from rfl,u.write kind ok (atom u slot) (number u idx) (atom u item)]⟩
    else none
  | .drop i =>
    if slot : s[i]? = some (.object .loan) then
      some ⟨true,s.set! i .vacant,m,fun u => by
        dsimp only [world]
        rw [dropLoan (atom u slot),Adapter.Env.put]
        rfl⟩
    else match kind : b.kind with
      | .view fmt =>
        if h : m = 2 ∧ s[i]? = some (.object .item) then
          some ⟨true,s.set! i .vacant,3,fun u => by
            obtain ⟨rfl,slot⟩ := h
            dsimp only [world]
            rw [u.drop kind (atom u slot),Adapter.Env.put]
            rfl⟩
        else none
      | _ => none
  | _ => none

private def compare (b : Case) (f : IR.Cmp) (a c : Number) : Option (Adapter.Comparison (world b) f a c) :=
  match f,a,c with
  | .lt,.ref .index,.ref .size =>
    if h : b.kind.dense then some ⟨b.present,fun u => u.guard_ h⟩ else none
  | .lt,.ref .index,.lit 1 =>
    if h : b.kind = .cell then some ⟨b.present,fun u => u.cellGuard h⟩ else none
  | _,_,_ => none

private def calculate (b : Case) (f : IR.Bin) (a c : Number) : Option (Adapter.Calculation (world b) f a c) :=
  match f,a,c with
  | .add,.ref .first,.ref .index => some ⟨.ref .absolute,fun _ => rfl⟩
  | _,_,_ => none

def Case.reader (b : Case) (p : Checked) : Adapter.Reader (world b) p :=
  {primitive := primitive b,compare := compare b,calculate := calculate b}

end Vive.Compiler.Correspondence.ResidentEdit
