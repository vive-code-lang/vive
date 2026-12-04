-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Traversal.Seek.Worker
import ViveProofs.Libraries.BTree.Traversal.Start.Worker

namespace ViveProofs.Libraries.BTree

open Vive.Core Reference Library IndexedSort

namespace Cursor

open Traversal

def image (v : Arena) (r : UInt64) (k : Nat) (t : Tape) :=
  Value.record [t.value,.word (handleAt v r k).toUInt64,.word r]

namespace Open

abbrev Needle := Option (Value × UInt64)

def index (query : Bool) := if query then 4 else 2
def actuals (query : Bool) := if query then [0,1,2,3,5,6] else [0,1,3,4]

def code (target : String) (query : Bool) : List Instr :=
  let i := index query
  [.step (.call target [] (actuals query) []) 1 4,
   .step (.set (i+3) (.reg (i-1))) 2 2,
   .step (.pack i [i+1,i+2,i+3]) 3 3,.ret true,.ret false]

def Body_ (p : Checked) (q : CheckedProc) (key : StructuralKeys.Plan) : Bool → Type
  | true => Seek.Layout p q key
  | false => Start.Layout p q

def read (p : Checked) (q : CheckedProc) (key : StructuralKeys.Plan) : (mode : Bool) → Option (Body_ p q key mode)
  | true => Seek.inspect p q key
  | false => Start.inspect p q

structure Layout (p : Checked) (q : CheckedProc) (key : StructuralKeys.Plan) (mode : Bool) where
  ctor : Target p
  body : Body q (code ctor.name mode) 3
  callee : Body_ p ctor.proc key mode

def inspect (p : Checked) (q : CheckedProc) (key : StructuralKeys.Plan) (mode : Bool) : Option (Layout p q key mode) := do
  let t ← target p q 0
  return ⟨t,(← body? q (code t.name mode) 3).down,← read p t.proc key mode⟩

def params (v : Arena) (needle : Needle) (r : UInt64) (result : Option Value) :=
  match needle with
  | none => #[ref v.object,word r,result]
  | some n => #[ref v.object,ref n.1,word n.2,word r,result]

def args (v : Arena) (needle : Needle) (r : UInt64) (k : Nat) (out : Option Tape) :=
  params v needle r (out.map (image v r k))

def inner (v : Arena) (needle : Needle) (r : UInt64) (k : Nat) (out : Option Tape) :=
  (params v needle r (out.map Tape.value)).push (stored v r k out)

def base (v : Arena) (needle : Needle) (r : UInt64) :=
  let init := Bank.empty.set 0 (ref v.object)
  match needle with
  | none => init.put 1 r
  | some n => ((init.set 1 (ref n.1)).put 2 n.2).put 3 r

private theorem wrap {v : Arena} {x : Needle} {t : Option Tape} (g : Layout p q key x.isSome)
    (ran : Returns p pol fuel (Machine.frame g.ctor.proc (inner v x r k none)) m t.isSome (inner v x r k t) after_) :
    ∃ cost, Returns p pol cost (Machine.frame q (args v x r k none)) m t.isSome (args v x r k t) after_ := by
  let i := index x.isSome
  let store := base v x r
  apply StructuralKeys.Owned.returns
  refine Produces.start g.body (n:=i+4) (s:=store) ?_ (by cases x <;> rfl)
  refine At.call g.ctor (g.body.site 0) (fun b => (b.set (i+1) (t.map Tape.value)).set (i+2) (stored v r k t)) ran
    (by cases x <;> rfl) (by cases x <;> apply Nat.le_refl)
    (restore_pair (by cases x <;> simp [i,index,actuals]) (by cases x <;> simp [i,index,actuals]) (by cases x <;> rfl)) ?_
  cases t with
  | none => exact At.finish (g.body.site 4) (args v x r k none) (by cases x <;> rfl) ⟨rfl,rfl,rfl⟩
  | some t =>
    refine At.write (g.body.site 1) (i+3) r (by cases x <;> rfl) ?_
    refine At.advance (g.body.site 2) (ok:=true) (t:=store.set i (some (image v r k t))) (after:=after_) (by cases x <;> rfl) ?_
    exact At.finish (g.body.site 3) (args v x r k t) (by cases x <;> rfl) ⟨rfl,rfl,rfl⟩

def Result (p : Checked) (pol : RunPolicy) (q : CheckedProc) (v : Arena) (m : Memory) (width : Nat)
    (x : Needle) (r : UInt64) (k : Nat) :=
  ∃ cost t mem, Returns p pol cost (Machine.frame q (args v x r k none)) m t.isSome (args v x r k t) mem ∧
    Acquired v r k pol width m t mem

theorem start (g : Layout p q key false) (v : Arena) (r : UInt64) (tree : Shape v z) :
    Result p pol q v m (needed v z) none r (first r 0 v.n) := by
  obtain ⟨_,out,_,ran,claim⟩ := Start.worker (pol:=pol) (m:=m) g.callee v r tree
  obtain ⟨cost,run_⟩ := wrap (x:=none) (v:=v) (r:=r) (k:=first r 0 v.n) (t:=out) g ran
  exact ⟨cost,_,_,run_,claim⟩

theorem seek {v : Arena} (g : Layout p q v.projection true) (x : Query v) (cut : x.Cut k) (tree : Shape v z) :
    Result p pol q v m (needed v z) (some (x.needle,x.exclusive)) x.reverse k := by
  obtain ⟨_,out,_,ran,claim⟩ := Seek.worker (pol:=pol) (m:=m) g.callee x cut tree
  obtain ⟨cost,run_⟩ := wrap (x:=some (x.needle,x.exclusive)) (v:=v) (r:=x.reverse) (k:=k) (t:=out) g ran
  exact ⟨cost,_,_,run_,claim⟩

end Open

end Cursor

end ViveProofs.Libraries.BTree
