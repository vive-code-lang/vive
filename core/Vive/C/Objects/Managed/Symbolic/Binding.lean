-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Objects.Managed.Symbolic.Through
import Vive.C.Service.Body.Calls

namespace Vive.C.Objects.Managed.Symbolic
open Service.Body
open Service.Body.Objects
open Storage (Types Location Data)

def passing (e : Env) : Passing → Passing
  | .value v => .value (materialize e v)
  | x => x

def supplied (e : Env) (x : Mapped.Body.Variable × Passing) := (x.1,passing e x.2)

def homes (e : Env) (x : Homes) := (x.1,cells e x.2)

private theorem zip_ (ts : List Mapped.Body.Variable) (xs : List Passing) :
    ts.zip (xs.map (passing e)) = (ts.zip xs).map (supplied e) := by
  induction ts generalizing xs with
  | nil => simp
  | cons x ts ih => cases xs <;> simp [ih,supplied]

private theorem adapt_to (x : Mapped.Body.Variable × Passing) :
    Through (passing e) (adapt ts x.1 x.2) (adapt ts x.1 (passing e x.2)) := by
  rcases x with ⟨t,a⟩
  cases a <;> try {apply Through.returns; rfl}
  simp only [adapt,passing]
  split
  · apply Through.static
    intro _
    apply Through.static
    intro _
    apply Through.returns
    rfl
  intro v hit
  obtain ⟨_,_,rest⟩ := Option.bind_eq_some.mp hit
  obtain ⟨bytes,_,rest⟩ := Option.bind_eq_some.mp rest
  obtain ⟨out,unpack,eqn⟩ := Option.bind_eq_some.mp rest
  cases eqn
  have same := unpacked (e:=e) (ts:=ts) (ty:=storageType t.ty) (bits:=bytes)
  simp only [unpack,Option.getD_some] at same
  simpa only [passing,same] using hit

private theorem references (xs : List Passing) :
    (xs.map (passing e)).filterMap (referenced ts) = xs.filterMap (referenced ts) := by
  have h : ∀ a, referenced ts (passing e a) = referenced ts a := by intro a; cases a <;> rfl
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons,List.filterMap_cons,h,ih]

private theorem growing : cells e (xs.push v) = (cells e xs).push (v.map (materialize e)) := by
  simp [cells]

theorem parameter (s : Homes) (x : Mapped.Body.Variable × Passing) :
    Through (homes e) (Function.parameter f serial_ s x) (f.parameter serial_ (homes e s) (supplied e x)) := by
  rcases s with ⟨refs,hs⟩
  rcases x with ⟨t,a⟩
  cases a <;> simp only [Function.parameter,homes,supplied,passing,width,type]
  · apply Through.static
    intro _
    apply Through.returns
    rfl
  · apply Through.static
    intro _
    apply Through.static
    intro _
    apply Through.returns
    rw [homes,growing]
    rfl
  · exact Through.failed

theorem declared (s : Homes) (x : Mapped.Body.Variable) :
    Through (homes e) (Function.declare f serial_ s x) (f.declare serial_ (homes e s) x) := by
  rcases s with ⟨refs,hs⟩
  simp only [Function.declare,homes,width]
  apply Through.static
  intro _
  apply Through.returns
  rw [homes,growing]
  cases f.literals.lookup x.slot <;> rfl

private theorem temps : cells e (xs ++ Array.replicate n none) = cells e xs ++ Array.replicate n none := by
  simp [cells]

theorem bound : Through (active e) (Definitions.bindArgs defs name w args rows reserve seen)
    (defs.bindArgs name (fill e w) (args.map (passing e)) rows reserve seen) := by
  simp only [Definitions.bindArgs,List.length_map,zip_,serial,life,cellCount]
  apply Through.static
  intro fn
  apply Through.static
  intro _
  apply Through.bind (Through.inputs _ (adapt_to (ts:=fn.types) (e:=e)))
  intro args'
  simp only [references,zip_,List.length_map]
  apply Through.static
  intro _
  apply Through.bind (Through.foldInputs _ (parameter (f:=fn) (e:=e)))
  intro state
  apply Through.bind (Through.foldl _ (declared (f:=fn) (e:=e)))
  rintro ⟨refs,hs⟩
  simp only [homes,width,fill]
  apply Through.static
  intro _
  cases Vive.C.Service.Banks.enter [] fn.privateRows (reserve.getD w.nextBank)
  apply Through.returns
  simp only [active,fill,temps]

end Vive.C.Objects.Managed.Symbolic
