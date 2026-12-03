-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.IndexedSort.Elements

namespace ViveProofs.Libraries.IndexedSort

open Vive.Core Reference Library
open ViveProofs.Objects (Window)

def ref (x : Value) : Option Value := some (.reference x)

def pair (x y : Value) (r : UInt64) : Slots := #[ref x,ref y,word r]

/-- A comparison worker on references to successfully decoded values.
    The result is 0 for a pair to be exchanged by insertion and nonzero
    for a pair already ordered. -/
def Comparator (p : Checked) (pol : RunPolicy) (q : CheckedProc) (sh : ObjectShape) (ord : Order Value) :=
  ∀ x y, Window.Loaded sh x → Window.Loaded sh y → ∀ m, ∃ fuel r,
    Returns p pol fuel (Machine.frame q (pair x y 1)) m true (pair x y r) m ∧ Three ord x y r

def cmpCode (sh : ObjectShape) (callee : String) : List Instr :=
  [.step (.set 8 (.reg 1)) 1 1,
   .step (.set 9 (.reg 2)) 2 2,
   .step (.object (.read 4 0 (.reg 1) sh)) 3 9,
   .step (.object (.read 5 0 (.reg 2) sh)) 4 9,
   .step (.borrow 6 4 { indirect := false, fieldsRev := [] }) 5 5,
   .step (.borrow 7 5 { indirect := false, fieldsRev := [] }) 6 6,
   .step (.set 3 (.lit 1)) 7 7,
   .step (.call callee [] [6, 7, 3] []) 10 10,
   .ret true,
   .ret false,
   .step (.endLoans [6, 7]) 11 11,
   .jump 8]

def swapCode (sh : ObjectShape) : List Instr :=
  [.step (.set 5 (.reg 1)) 1 1,
   .step (.set 6 (.reg 2)) 2 2,
   .step (.object (.read 3 0 (.reg 1) sh)) 3 7,
   .step (.object (.read 4 0 (.reg 2) sh)) 4 7,
   .step (.object (.write 0 (.reg 1) 4 sh)) 5 7,
   .step (.object (.write 0 (.reg 2) 3 sh)) 6 7,
   .ret true,
   .ret false]

structure Workers (g : Kernel p q) (sh : ObjectShape) where
  layout : ViveProofs.Objects.Law sh
  reference : Target p
  cmp : Body g.h.cmp.proc (cmpCode sh reference.name) 6
  swapAt : Body g.h.swapAt.proc (swapCode sh) 4

def workers? [DecidableEq Instr] (g : Kernel p q) (sh : ObjectShape) : Option (Workers g sh) := do
  let layout ← Objects.inspect sh
  let reference ← target p g.h.cmp.proc 7
  let cmp ← body? g.h.cmp.proc (cmpCode sh reference.name) 6
  let swapAt ← body? g.h.swapAt.proc (swapCode sh) 4
  return ⟨layout.down,reference,cmp.down,swapAt.down⟩

def shape? (g : Kernel p q) : Option ObjectShape := do
  let .step (.object (.read _ _ _ sh)) .. ← g.h.cmp.proc.code[2]? | none
  return sh

theorem At.load (w : Window) (site : q.code[pc]? = some (.step (.object (.read dst src idx w.shape)) yes no))
    (view_ : readByteView (packed n s) src = .ok w.view) (index : readArg (packed n s) idx = .ok i.toUInt64)
    (update : ∀ value, (packed n s).set! dst (some value) = packed n (s.set dst (some value)))
    (bound : i < w.n) (fits : w.n < UInt64.size)
    (pass : ∀ value, w.get m i = some value → At p pol q n yes m (s.set dst (some value)) P)
    (fail : w.get m i = none → At p pol q n no m s P) : At p pol q n pc m s P := by
  have read := w.read (m := m) (pol := pol) (dst := dst) view_ index (Nat.lt_trans bound fits)
  rw [if_pos bound] at read
  cases found : w.get m i with
  | none =>
    rw [found] at read
    exact advance site read (fail found)
  | some x =>
    simp only [found,update] at read
    exact advance site read (pass x found)

theorem At.store (w : Window) (site : q.code[pc]? = some (.step (.object (.write dst idx src w.shape)) yes no))
    (view_ : readByteView (packed n s) dst = .ok w.view) (index : readArg (packed n s) idx = .ok i.toUInt64)
    (source : liveAt (packed n s) src = .ok value) (bound : i < w.n) (fits : w.n < UInt64.size)
    (next : At p pol q n yes (w.set m i value) s P) : At p pol q n pc m s P := by
  exact advance site ((w.write view_ index source (Nat.lt_trans bound fits)).trans (if_pos bound)) next

theorem At.borrow (site : q.code[pc]? = some (.step (.borrow i from_ path) yes no)) (x : Value)
    (op : runOp pol (packed n s) m (.borrow i from_ path) = .ok ⟨true,packed n (s.set i (ref x)),m⟩)
    (next : At p pol q n yes m (s.set i (ref x)) P) : At p pol q n pc m s P := advance site op next

theorem At.endLoans (site : q.code[pc]? = some (.step (.endLoans [i,j]) yes no))
    (op : runOp pol (packed n s) m (.endLoans [i,j]) = .ok ⟨true,packed n ((s.set i none).set j none),m⟩)
    (next : At p pol q n yes m ((s.set i none).set j none) P) : At p pol q n pc m s P := advance site op next

section

variable {w : Window} {g : Kernel p q} {o : Order Value} {fit : w.n < UInt64.size} {initial : Memory}
  (h : Workers g w.shape)

private def bank (w : Window) (i j : Nat) : Bank :=
  ((Bank.empty.set 0 (some (.byteView w.view))).set 1 (reg i)).set 2 (reg j)

private theorem early (valid : (model w o initial fit).ready m) (pos : i < w.n) (bad : w.get m i = none) :
    (model w o initial fit).mayRefuse := ⟨i,pos,(valid.2 i).mp bad⟩

private theorem Workers.compare (cmp : Comparator p pol h.reference.proc w.shape o)
    (valid : (model w o initial fit).ready m) (left : i < w.n) (right : j < w.n) :
    let v := model w o initial fit
    Produces p pol (Machine.frame g.h.cmp.proc (v.cmpArgs i j none)) m (fun ok out t =>
      ∃ r, ok = r.isSome ∧ out = v.cmpArgs i j r ∧ t = m ∧
        match r with
        | none => v.mayRefuse
        | some raw => v.compared m i j raw) := by
  let v := model w o initial fit
  refine Produces.start h.cmp (s := bank w i j) (n := 10) ?_ rfl
  refine At.write (h.cmp.site 0) 8 i.toUInt64 rfl ?_
  refine At.write (h.cmp.site 1) 9 j.toUInt64 rfl ?_
  refine At.load w (h.cmp.site 2) rfl rfl (fun _ => rfl) left fit ?_ ?_
  rotate_left
  · intro bad
    exact At.finish (h.cmp.site 9) (v.cmpArgs i j none) rfl ⟨none,rfl,rfl,rfl,early valid left bad⟩
  intro x hx
  refine At.load w (h.cmp.site 3) rfl rfl (fun _ => rfl) right fit ?_ ?_
  rotate_left
  · intro bad
    exact At.finish (h.cmp.site 9) (v.cmpArgs i j none) rfl ⟨none,rfl,rfl,rfl,early valid right bad⟩
  intro y hy
  refine At.borrow (h.cmp.site 4) x rfl ?_
  refine At.borrow (h.cmp.site 5) y rfl ?_
  refine At.write (h.cmp.site 6) 3 1 rfl ?_
  obtain ⟨fuel,r,ran,ordered⟩ := cmp x y (w.loaded hx) (w.loaded hy) m
  refine At.call h.reference (h.cmp.site 7) (·.put 3 r) ran rfl (by exact Nat.le_refl 3)
    (restore_set (by simp) rfl) ?_
  refine At.endLoans (h.cmp.site 10) rfl (At.jump (h.cmp.site 11) ?_)
  refine At.finish (h.cmp.site 8) (v.cmpArgs i j (some r)) rfl ⟨some r,rfl,rfl,rfl,?_⟩
  change Three (Cell.order o) (element i (w.get m i)) (element j (w.get m j)) r
  rw [hx,hy]
  exact ⟨ordered.valid,ordered.left,ordered.right⟩

include h in
private theorem Workers.swap (backing : w.backed initial) (valid : (model w o initial fit).ready m)
    (left : i < w.n) (right : j < w.n) :
    let v := model w o initial fit
    Produces p pol (Machine.frame g.h.swapAt.proc (v.swapArgs i j)) m (fun ok out t =>
      out = v.swapArgs i j ∧ if ok then v.ready t ∧ v.read t = swap (v.read m) i j else t = m ∧ v.mayRefuse) := by
  let v := model w o initial fit
  refine Produces.start h.swapAt (s := bank w i j) (n := 7) ?_ rfl
  refine At.write (h.swapAt.site 0) 5 i.toUInt64 rfl ?_
  refine At.write (h.swapAt.site 1) 6 j.toUInt64 rfl ?_
  refine At.load w (h.swapAt.site 2) rfl rfl (fun _ => rfl) left fit ?_ ?_
  rotate_left
  · intro bad
    exact At.finish (h.swapAt.site 7) (v.swapArgs i j) rfl ⟨rfl,rfl,early valid left bad⟩
  intro x hx
  refine At.load w (h.swapAt.site 3) rfl rfl (fun _ => rfl) right fit ?_ ?_
  rotate_left
  · intro bad
    exact At.finish (h.swapAt.site 7) (v.swapArgs i j) rfl ⟨rfl,rfl,early valid right bad⟩
  intro y hy
  refine At.store w (h.swapAt.site 4) (value := y) rfl rfl rfl left fit ?_
  refine At.store w (h.swapAt.site 5) (value := x) rfl rfl rfl right fit ?_
  obtain ⟨frame,after⟩ := w.exchanged h.layout (valid.1.valid backing) left right hx hy
  obtain ⟨same,bad⟩ := changed w hx hy after
  exact At.finish (h.swapAt.site 6) (v.swapArgs i j) rfl
    ⟨rfl,⟨valid.1.trans frame,fun k => (bad k).trans (valid.2 k)⟩,same⟩

private theorem Workers.access (backing : w.backed initial) (cmp : Comparator p pol h.reference.proc w.shape o) :
    Access p pol g.h (model w o initial fit) := by
  constructor
  · intro m i j valid left right
    obtain ⟨fuel,_,_,_,ran,r,rfl,rfl,rfl,post⟩ := h.compare cmp valid left right
    exact ⟨fuel,r,ran,post⟩
  · intro m i j valid left right
    obtain ⟨fuel,ok,_,after,ran,rfl,post⟩ := h.swap (pol := pol) backing valid left right
    exact ⟨fuel,ok,after,ran,post⟩

def input (w : Window) : Slots := #[some (.byteView w.view)]

/-- Pure specification of the two concrete helpers discharges every
    storage premise of the sort. The comparator sees only loaded values. -/
theorem Workers.run (backing : w.backed m) (size : w.n < UInt64.size)
    (cmp : Comparator p pol h.reference.proc w.shape o) :
    Produces p pol (Machine.frame q (input w)) m
      (fun ok out t => out = input w ∧ Outcome w o m ok t) := by
  have access := h.access (fit := size) backing cmp
  have exec := g.run access (m := m) ⟨rfl,rfl⟩ ⟨.refl,fun _ => Iff.rfl⟩
  apply exec.weaken
  rintro ok out t ⟨same,hold,permit,proof⟩
  exact ⟨same,outcome w hold permit proof⟩

end

end ViveProofs.Libraries.IndexedSort
