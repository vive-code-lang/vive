-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Objects.Managed.Symbolic.Binding
import Vive.C.Storage.Word

namespace Vive.C.Objects.Managed.Symbolic
open Service.Body
open Service.Body.Objects
open Storage (Types Location Data)

theorem intWord (v : UInt64) : Core.intWord v.toNat = v := by
  change UInt64.ofNat (((v.toNat : Int) % (2^64)).toNat) = v
  rw [Storage.Word.fits]
  simp

theorem root : rootSlot (fill e w) l = rootSlot w l := rfl

theorem get_to : Through (materialize e) (Service.Body.get w f x) (Service.Body.get (fill e w) f x) := by
  simp only [Service.Body.get,root,bind_pure,pure_bind]
  apply Through.static
  intro l
  split
  · rename_i i _
    intro v hit
    simp [fill,Symbolic.read]
    cases h : w.cells[i]? with
    | none => simp [h] at hit
    | some x => simp [h] at hit; simp [hit]
  · have getBytes : Through id (Objects.bytes f.fn.types w l) (Objects.bytes f.fn.types (fill e w) l) := bytes
    apply Through.bind getBytes
    intro bs v hit
    have same := unpacked (e:=e) (ts:=f.fn.types) (ty:=l.ty) (bits:=bs)
    simp only [hit,Option.getD_some] at same
    exact same.symm ▸ hit

theorem actualWord (site : f.vars.id? p = some i) (ty : f.vars.type? i = some .word)
    (got : Service.Body.get w f i = some (.word n)) : Service.Body.eval f w (.load (.outer p)) = some n := by
  have addr : Service.Body.locate f.vars p = 2*i+1 := by simp [Service.Body.locate,site]
  have valid : (2*i+1)%2 = 1 := by omega
  simp [Service.Body.eval,Scalar.Expr.eval,Scalar.State.lookup,Scalar.State.enter,addr,contents,guard,valid,ty,got,Datum.scalar,intWord]

def wordArg (a : Active) (place_ : Scalar.Place) : Option Passing := do
  let i ← a.frame.vars.id? place_
  guard (a.frame.vars.type? i == some .word)
  let v ← Service.Body.get a.world a.frame i
  guard (v matches .parameter _ | .word _)
  return .value v

theorem direct (e : Env) : Through (passing e) (wordArg a p) ((Actual.value (.load (.outer p))).pass (active e a)) := by
  intro v hit
  obtain ⟨i,site,rest⟩ := Option.bind_eq_some.mp hit
  obtain ⟨_,typed,rest⟩ := Option.bind_eq_some.mp rest
  obtain ⟨x,got,rest⟩ := Option.bind_eq_some.mp rest
  obtain ⟨_,kind,ok⟩ := Option.bind_eq_some.mp rest
  cases ok
  have ty : a.frame.vars.type? i = some .word := by
    simpa [guard] using typed
  have restored := get_to (e:=e) got
  cases x <;> try contradiction
  all_goals
    simp only [materialize] at restored
    have h := actualWord site ty restored
    simp [Actual.pass,active,h,passing,materialize]

end Vive.C.Objects.Managed.Symbolic
