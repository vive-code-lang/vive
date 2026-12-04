-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Objects.Managed.Symbolic.Cleanup
import Vive.C.Service.Body.Objects.Context
import Vive.C.Storage.Transport

namespace Vive.C.Objects.Managed.Symbolic
open Service.Body
open Service.Body.Objects
open Storage (Types Location Data)

/-- The library boundary in this symbolic evaluator admits the
    storage allocation methods and declared finalizer calls. -/
def admissibleCall (name : String) (xs : List Storage.Value) : Bool :=
  !Views.Search.known name && ((resize? name).isSome ||
    (name != "vv_compact_unread" && name != "vv_compact_slice_open" && name != "vv_slice_open" &&
      (xs matches [.pointer _])))

def localContext (allow : Bool) (f : Frame) : Storage.Context World :=
  let ctx := context allow f
  {ctx with invoke := fun w fn raw vs => if admissibleCall fn vs then ctx.invoke w fn raw vs else none}

private theorem release_case (search : Views.Search.known name = false) (resize_ : resize? name = none)
    (h : name ≠ "vv_compact_unread") (h' : name ≠ "vv_compact_slice_open") (h'' : name ≠ "vv_slice_open") :
    library cat w allow name raw [.pointer p] = (do return (.object "void" #[], ← release cat name w p)) := by
  simp [library,search,resize_,h,h',h'']

theorem permitted (h : admissibleCall name xs) :
    Through (last e) (library cat w allow name raw xs) (library cat (fill e w) allow name raw xs) := by
  obtain ⟨search,hs⟩ := Bool.and_eq_true_iff.mp h
  simp at search
  cases rz : resize? name with
  | some v =>
    rcases v with ⟨k,m⟩
    simp [library,search,rz]
    exact resize_to
  | none =>
    simp [rz] at hs
    obtain ⟨⟨⟨without,h'⟩,h''⟩,one⟩ := hs
    have ptr : ∃ p, xs = [.pointer p] := by
      split at one
      · exact ⟨_,rfl⟩
      · cases one
    obtain ⟨p,rfl⟩ := ptr
    simp only [release_case search rz without h' h'']
    apply Through.bind (release_to _ _)
    intro _
    apply Through.returns
    rfl

private theorem effects (allow : Bool) (e : Env) (f : Frame) (w : World) (n : String) (r : Storage.Arguments) (args : List Storage.Value)
    (used : (localContext allow f).invoke w n r args = some (v,s)) :
    (context allow f).invoke (fill e w) n r args = some (v,fill e s) := by
  simp only [localContext] at used
  split at used
  · rename_i ok
    simp only [context] at used ⊢
    have go := permitted (e:=e) (cat:=f.fn.catalog) (w:=w) (allow:=allow) (raw:=r) ok (v:=(v,s)) used
    exact go
  · cases used

theorem model {allow : Bool} {e : Env} (f : Frame) : Storage.Transport.Model (fill e) (localContext allow f) (context allow f) where
  types := rfl
  variable_ _ _ := binding
  load := loaded
  store := stored
  invoke := effects _ _ _ _ _ _ _

theorem argument (f : Frame) (t : Storage.Term) :
    Storage.Transport.Lifts (fill e) ((localContext allow f).val (Storage.evaluate (localContext allow f) t))
      ((context allow f).val (Storage.evaluate (context allow f) t)) :=
  Storage.Transport.converted (model _) (Storage.Transport.expression (model _) t)

theorem instruction (f : Frame) (op : Storage.Action) :
    Through (last e) ((op.run (localContext allow f)).runOne w) ((op.run (context allow f)).runOne (fill e w)) := by
  rintro ⟨x,s⟩ hit
  exact Storage.Transport.Lifts.runOne (Storage.Transport.action (model _) op) hit

end Vive.C.Objects.Managed.Symbolic
