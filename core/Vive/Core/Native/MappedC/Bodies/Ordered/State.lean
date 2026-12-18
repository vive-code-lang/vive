-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.MappedC.Bodies.Ordered.Affine

/-! Facts for one admitted lap. The region's bound, borrowed
descriptor and private counters must survive an ordinary store
for subsequent labels to retain these facts. -/
namespace Vive.Core.Native.MappedC.Bodies.Ordered
open Vive.C.Mapped.Body (Region Vars Gate Iteration Updates Block Test)

structure Scope where
  region : Region
  forms : Forms
  deriving DecidableEq, Repr

abbrev Mode := Option Scope

def initial (r : Region) : Updates := r.iteration.elim [] Iteration.initial
def advances (r : Region) : Updates := r.iteration.elim [] Iteration.advance
def clock (r : Region) : List Nat := r.iteration.elim [] fun it => [it.lap,it.laps]
def protectedSlots (r : Region) := r.gate.limit :: (r.gate.views ++ clock r)
def seed (vs : Vars) (r : Region) := written vs [(r.gate.counter,.coordinate)] (initial r)

def fastTest (r : Region) :=
  match r.iteration,r.continuesOnTrue with
  | some it,true => Test.cmp .lt (.reg it.lap) (.reg it.laps)
  | _,_ => r.slow.test

def disjoint (xs ys : List Nat) : Prop := ∀ i ∈ xs, i ∉ ys
instance : Decidable (disjoint xs ys) := by unfold disjoint; infer_instance

def privateCells (r : Region) (forms : Forms) :=
  (clock r).Nodup ∧ disjoint (clock r) (forms.map Prod.fst) ∧
    disjoint (clock r) ((initial r).map Prod.fst) ∧ disjoint (clock r) ((advances r).map Prod.fst)
instance : Decidable (privateCells r forms) := by unfold privateCells; infer_instance

def sequence (row : Row) (slot : Nat) := row.any fun (i,ty) => i == slot && (ty matches .host (.slice _))
def initialized (g : Gate) (row : Row) :=
  (g.counter,.word) ∈ row ∧ (g.limit,.word) ∈ row ∧ ∀ v ∈ g.views, sequence row v
instance : Decidable (initialized g row) := by unfold initialized; infer_instance

def Legal (vs : Vars) (row : Row) (r : Region) (forms : Forms) :=
  r.gate.scale ≠ 0 ∧ r.gate.compares r.continuesOnTrue r.slow.test ∧ r.fast.test = fastTest r ∧
  initialized r.gate row ∧ disjoint (row.map Prod.fst) (Vive.C.Mapped.Body.destinations r.iteration) ∧
  seed vs r = some forms ∧ (r.gate.counter,.coordinate) ∈ forms ∧ privateCells r forms
instance : Decidable (Legal vs row r forms) := by unfold Legal; infer_instance

def shifted (delta : UInt64) (before after_ : Forms) := ∀ pair ∈ after_, (pair.1,pair.2.next delta) ∈ before
instance : Decidable (shifted d pre post) := by unfold shifted; infer_instance

def Repeats (vs : Vars) (scope : Scope) (r : Region) (forms : Forms) :=
  scope.region = r ∧ (written vs scope.forms (advances r)).any (fun fs => decide (shifted r.gate.delta fs forms))
instance : Decidable (Repeats vs scope r forms) := by unfold Repeats; infer_instance

def Always (vs : Vars) (s : Mode) (r : Region) (fs : Forms) (entry : Bool) :=
  if entry then r.gate.window matches .capacity _ else s.any (fun t => decide (Repeats vs t r fs))
instance : Decidable (Always vs s r fs e) := by unfold Always; infer_instance

def Scope.stored (s : Scope) (dst : Nat) (f : Option Affine) : Mode :=
  if dst ∈ protectedSlots s.region then none else
    some {s with forms := f.elim (s.forms.forget dst) (s.forms.record dst)}

def Mode.store (vs : Vars) (s : Mode) (dst : Nat) (e : Vive.C.Mapped.Body.Expr) :=
  s.bind fun t => t.stored dst (term vs t.forms e)

def inherits (before after_ : Mode) :=
  match before,after_ with
  | _,none => True
  | none,some _ => False
  | some a,some b => a.region = b.region ∧ b.forms ⊆ a.forms

instance : Decidable (inherits a b) := by cases a <;> cases b <;> unfold inherits <;> infer_instance

def edges (vs : Vars) (s : Mode) : Block → List (String × Mode)
  | .negative .. | .owner .. | .ret .. | .fragment .. | .call .. | .product .. | .inject .. | .extract .. => []
  | .jump dst => [(dst,s)]
  | .assign d e dst => [(dst,Mode.store vs s d e)]
  | .get d v elem idx yes no => [(yes,Mode.store vs s d (.item v elem idx)),(no,s)]
  | .branch _ yes no => [(yes,s),(no,s)]
  | .guarded r cold hot =>
    edges vs none cold ++ edges vs ((seed vs r).map (Scope.mk r)) hot
  | .ordered r _ =>
    let next := (seed vs r).map (Scope.mk r)
    [(r.slow.yes,none),(r.slow.no,none),(r.fast.yes,if r.continuesOnTrue then next else none),
      (r.fast.no,if r.continuesOnTrue then none else next)]

end Vive.Core.Native.MappedC.Bodies.Ordered
