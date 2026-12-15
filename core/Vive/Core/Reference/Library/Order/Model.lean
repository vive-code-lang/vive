-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Adapter.Cases
import Vive.Core.Reference.Library.Order.Domain

/-! The five ordinary order methods compare mathematical integers
    in one nominal domain. A valid extrema query returns its exact
    input word. Predicates return logical zero or one. -/
namespace Vive.Core.Reference.Library.Order

open Adapter

/-- The reversed comparison keeps the first argument on a tie. -/
inductive Operation where
  | min (rev : Bool := false)
  | max (rev : Bool := false)
  | same | less | within
  deriving DecidableEq
def Operation.all : List Operation := [.min,.max,.same,.less,.min true,.max true,.within]
def Operation.name : Operation → String
  | .min _ => "min" | .max _ => "max" | .same => "same" | .less => "less" | .within => "within"
def Operation.boolean : Operation → Bool | .min _ | .max _ => false | _ => true
def Operation.arity (q : Operation) := if q = .within then 3 else 2
def Operation.shape (q : Operation) (p : CheckedProc) :=
  let t := (p.decl.args.head?.map (·.ty)).getD .word
  let result := if q.boolean && p.decl.args[q.arity]?.any (·.ty == .boolean) then Ty.boolean else t
  t.intDomain?.isSome ∧
    p.decl.args.map (fun s => (s.ty,s.live)) = List.replicate q.arity (t,true) ++ [(result,false)]
instance (q : Operation) (p : CheckedProc) : Decidable (q.shape p) := by unfold Operation.shape; infer_instance

inductive ArgName where | x | y | z
  deriving DecidableEq
structure Request where
  x : UInt64
  y : UInt64
  z : UInt64
  policy : RunPolicy
  mem : Memory
def Request.arg (r : Request) : ArgName → UInt64 | .x => r.x | .y => r.y | .z => r.z
def inputs (q : Operation) (x y z out : α) := if q = .within then #[x,y,z,out] else #[x,y,out]
def Domain.value (d : Domain) (w : UInt64) : Value := d.narrow.elim (.word w) (fun t => integerValue t w)
def frame (q : Operation) (d : Domain) (r : Request) (out : Option Value) :=
  inputs q (some (d.value r.x)) (some (d.value r.y)) (some (d.value r.z)) out

/-- For a narrow input, the caller supplies a value representable at its
    declared width. The 64-bit model covers every input word, including
    those rejected by a range check. -/
def Ready (d : Domain) (r : Request) : Prop :=
  ∀ t ∈ d.narrow, ∀ i, t.rep.lower ≤ d.read (r.arg i) ∧ d.read (r.arg i) ≤ t.rep.upper
abbrev Arguments (d : Domain) := {r : Request // Ready d r}
def flag (b : Bool) : UInt64 := if b then 1 else 0
def admissible (q : Operation) (d : Domain) (r : Request) :=
  d.contains r.x ∧ d.contains r.y ∧ (q = .within → d.contains r.z)
instance (q : Operation) (d : Domain) (r : Request) : Decidable (admissible q d r) := inferInstanceAs (Decidable (_ ∧ _ ∧ _))

structure Trial where
  op : IR.Cmp
  a : ArgName
  b : ArgName

def first : Operation → Trial
  | .min false | .max true | .less => ⟨.lt,.x,.y⟩
  | .min true | .max false => ⟨.lt,.y,.x⟩
  | .same => ⟨.eq,.x,.y⟩
  | .within => ⟨.le,.y,.x⟩
def last : Trial := ⟨.le,.x,.z⟩
def Trial.value (t : Trial) (d : Domain) (r : Request) :=
  let a := d.read (r.arg t.a)
  let b := d.read (r.arg t.b)
  match t.op with
  | .eq => decide (a = b)
  | .le => decide (a ≤ b)
  | .lt => decide (a < b)
def test (q : Operation) := (first q).value
def upper (q : Operation) (d : Domain) (r : Request) := if q = .within then last.value d r else false
def answer (q : Operation) (d : Domain) (r : Request) := match q with
  | .min rev | .max rev => if test q d r != rev then r.x else r.y
  | .same | .less => flag (test q d r)
  | .within => flag (test q d r && upper q d r)

def spec (q : Operation) (d : Domain) (r : Request) : Call :=
  let value := (if q.boolean then Value.word else d.value) (answer q d r)
  ⟨frame q d r none,r.mem,r.policy,0,decide (admissible q d r),
    frame q d r (if admissible q d r then some value else none),r.mem⟩

def meaning (q : Operation) (x y z : Int) : Int := match q with
  | .min _ => min x y | .max _ => max x y
  | .same => if x=y then 1 else 0
  | .less => if x<y then 1 else 0
  | .within => if y≤x ∧ x≤z then 1 else 0
def readOut (q : Operation) (d : Domain) (x : UInt64) := if q.boolean then (x.toNat : Int) else d.read x

theorem exact_value (q : Operation) (d : Domain) (r : Request) :
    readOut q d (answer q d r) = meaning q (d.read r.x) (d.read r.y) (d.read r.z) := by
  cases q <;> (try cases ‹Bool›) <;> simp [readOut,Operation.boolean,meaning,answer,test,first,upper,last,Trial.value,Request.arg,flag]
  all_goals split <;> first | omega | simp_all

theorem reversed (d : Domain) (r : Request) (h : d.read r.z < d.read r.y) : answer .within d r = 0 := by
  have e := exact_value .within d r
  have no : ¬(d.read r.y ≤ d.read r.x ∧ d.read r.x ≤ d.read r.z) := by omega
  simp [readOut,Operation.boolean,meaning,no] at e
  exact UInt64.toNat_inj.mp (by change (answer .within d r).toNat = 0; omega)

structure Certificate (p : Checked) (proc : CheckedProc) (q : Operation) (d : Domain) where
  shape : q.shape proc
  worker : Implementation (fun x : Arguments d => spec q d x.val) p proc

end Vive.Core.Reference.Library.Order
