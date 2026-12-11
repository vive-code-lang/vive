-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Authored.Certificate
import ViveProofs.Libraries.Authored.Catalog.Within

/-! Successive source loans for a self-extension come from
    the original selected interval, even after appending clones
    to the backing. Any prefix may be recovered. -/
namespace ViveProofs.Libraries.Authored
open Vive.Core

namespace Copying.Within
open Reference (Value)
open Reference.Library.Collection.Cloning.Within
variable (lib : Inventory files) (t : Ty)
abbrev Method (name : String) (r : Rule) := Worker lib ("vector_extend_"++name) [t] r
def close (early : Bool) := if early then "within_into_partial" else "within_finish"
structure Family where
  start : Method lib t "from_within" Catalog.Within.begin_
  next : Method lib t "within_source" Catalog.Within.borrow_
  put : Method lib t "within_put" Catalog.Within.put_
  finish : (early : Bool) → Method lib t (close early) (Catalog.Within.finish_ early)
def certify : Result (Family lib t) := do
  let read n r := Worker.read lib n [t] r
  return ⟨←read _ _,←read _ _,←read _ _,←Worker.both fun e=>read ("vector_extend_"++close e) (Catalog.Within.finish_ e)⟩
variable {lib t} (f : Family lib t) (r : Request) (ys : List Value)
def loan :=
  let b := r.progress ys
  let v := some (Value.reference b.token)
  call b #[v,none] (r.chosen[ys.length]?.map fun x=>#[v,some (.reference x)])
def stored (v : Value) :=
  let b := (r.progress ys).given v
  call b #[some b.token,some v] (some #[some (r.progress (ys++[v])).token,none])
def settled (e : Bool) :=
  let b := r.progress ys
  let result := Value.buffer r.grant.cap (r.data.items++ys.toArray)
  call b #[some b.token,none] (if e || ys.length=r.width then some #[none,some result] else none)
structure Step : Prop where
  next : f.next.runs (loan r ys)
  put : ∀ v,ys.length<r.width → f.put.runs (stored r ys v)
  finish : ∀ early,(f.finish early).runs (settled r ys early)
theorem each (ok : r.grant.ok) (h : ys.length≤r.width) : Step f r ys := by
  let b := r.progress ys
  have valid := (r.accepted ok).1
  have eq : source b=loan r ys := by unfold source b;rw [r.original_ ys valid h];rfl
  refine ⟨by rw [←eq]; exact f.next.executes b,?_,?_⟩
  · intro v k
    have eq : append_ (b.given v)=stored r ys v := r.canPut ys ok v k
    rw [←eq];exact f.put.executes _
  · intro e
    have eq : finish e b=settled r ys e := by
      unfold finish b
      simp only [r.done ys valid h];rfl
    rw [←eq];exact (f.finish e).executes _
theorem Family.session (f : Family lib t) (r : Request) :
    f.start.runs r.spec ∧ (r.grant.ok → r.progress []=r.begin_ ∧
      ∀ ys : List Value,ys.length≤r.width → Step f r ys) :=
  ⟨f.start.executes _,fun ok=>⟨r.zero,fun ys h=>each f r ys ok h⟩⟩
end Copying.Within

end ViveProofs.Libraries.Authored
