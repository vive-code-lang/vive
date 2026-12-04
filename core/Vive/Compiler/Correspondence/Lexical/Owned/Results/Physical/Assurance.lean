-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.Owned.Results.Physical.Describe
import Vive.Compiler.Correspondence.Lexical.Owned.Results.Declaration

/-!
# A lexical payload under typed physical replies

The lexical protocol can establish its original result schema
using only the typed declaration of a supplied role. Each opaque
reply carries the parameter representations of its deployed exit.
The root receives the physical types of its own parameters. An
assurance also records whether it uses declared Surface inputs.
-/
namespace Vive.Compiler.Correspondence.Lexical.Owned.Results.Physical

open Core Reference
open FrameOccupancy.Composition (Layout Shaped layout Inputs)


def suppliers (prog : Exact.Program) (g : Checked) (ix : Index) : Rules := fun key =>
  match g.findProc? key with
  | none => empty
  | some q => ⟨[],output g.records ix (prog.contracts key) q.decl⟩

theorem received (covers : Covers g.records ix θ) : Supplied p (Exact.delivered p g : Supply σ) (suppliers p g ix) θ := by
  intro key xs m h bit out n k _ _ reply
  obtain ⟨q,raw,found,_,params,rfl⟩ := reply
  simp only [Rules.after,suppliers,found]
  exact output_holds covers params

def pre (r : Selection p names name) (needs : Bool) := if needs then r.proof.header.input else []

def Provides (r : Selection p names name) (g : Checked) (root : Proc) (premise : Profile Place) (roles : List Surface.Ty) :=
  ∀ {σ} {θ : Nominal} {args out : Slots} {m n} {h k : σ},
    Admits g.records r.proof.src.types roles θ → FrameOccupancy.Composition.Inputs g.records root args → Agrees premise θ args →
    Exact.Produces p (Exact.delivered p g) name args m h true out n k → r.proof.accepts θ out

structure Support (r : Selection p names name) (g : Checked) (root : Proc) (premise : Profile Place) where
  roles : List Surface.Ty
  establishes : Provides r g root premise roles

def Establishes (r : Selection p names name) (g : Checked) (root : Proc) (needs : Bool) (roles : List Surface.Ty) :=
  Provides r g root (pre r needs) roles

structure Assurance (r : Selection p names name) (g : Checked) (root : Proc) where
  needs : Bool
  roles : List Surface.Ty
  establishes : Establishes r g root needs roles

variable {p : Exact.Program} {g : Checked} {r : Selection p names name}

def Assurance.original (r : Selection p names name) (h : r.mode = .arbitrary) : Assurance r g root :=
  ⟨r.proof.typed,[],fun {_ _ _ _ _ _ _ _} _ _ inputs run => r.payload inputs (r.any h) run⟩

def result (r : Selection p names name) (g : Checked) (root : Proc) (premise : Profile Place) (ix : Index) : Contract :=
  {r.proof.header.spec false with input := premise ++ entry g.records ix root}

theorem verified {premise : Profile Place} {rs : List Surface.Ty} (proof : let ix := indexOf r.proof.src.types rs
      Verified p name (result r g root premise ix) (suppliers p g ix)) :
    Provides r g root premise rs := by
  intro σ θ args out m n h k covers typed inputs run
  have prior := inputs_hold covers.index typed
  have haveAll : Agrees (result r g root premise (indexOf r.proof.src.types rs)).input θ args :=
    List.forall_mem_append.mpr ⟨inputs,prior⟩
  exact proof (received covers.index) haveAll run _ (.head _)

private def use (r : Selection p names name) (g : Checked) (root : Proc) (roles : List Surface.Ty) (premise : Profile Place)
    (deps : Std.HashMap String Contract) : Result (Support r g root premise) := do
  let ix := indexOf r.proof.src.types roles
  let ⟨valid⟩ ← proveFamily p name (result r g root premise ix) (p.value (by simp [r.proof.source]))
    deps.keys (deps.getD · empty) (suppliers p g ix)
  return ⟨roles,verified valid⟩

private def withInputs (r : Selection p names name) (g : Checked) (roles : List Surface.Ty)
    (declared : Std.HashMap String Contract) : Std.HashMap String Contract :=
  let ix := indexOf r.proof.src.types roles
  declared.map fun key rule =>
    match g.findProc? key with
    | some q => {rule with input := entry g.records ix q.decl}
    | none => rule

private def findSupport (r : Selection p names name) (g : Checked) (root : Proc)
    (plain complete : Std.HashMap String Contract) (extra : Profile Place) : Result (Support r g root extra) :=
  let tryAt : List Surface.Ty → Core.Result (Support r g root extra) := fun ts => match use r g root ts extra plain with
    | .ok ev => .ok ev
    | .error _ => match use r g root ts extra (withInputs r g ts complete) with
      | .ok ev => .ok ev
      | .error _ => use r g root ts extra complete
  match tryAt [] with
  | .ok ev => .ok ev
  | .error _ => tryAt (requested complete.values)

def support (r : Selection p names name) (g : Checked) (root : Proc) (extra : Profile Place) :
    Result (Support r g root extra) :=
  if plain : r.mode = .arbitrary ∧ r.proof.typed = false then
    .ok ⟨[],fun {_ _ _ _ _ _ _ _} _ _ _ run => r.unconstrained plain.1 plain.2 run⟩
  else
    let deps := dependents p names name
    findSupport r g root (declarations p deps false) (declarations p deps true) extra

private def recover (r : Selection p names name) (g : Checked) (root : Proc) : Result (Assurance r g root) :=
  let deps := dependents p names name
  let find_ := findSupport r g root (declarations p deps false) (declarations p deps true)
  match find_ (pre r false) with
  | .ok ev => .ok ⟨false,ev.roles,ev.establishes⟩
  | .error _ => match find_ (pre r true) with
    | .ok ev => .ok ⟨true,ev.roles,ev.establishes⟩
    | .error why => .error why

def assure (r : Selection p names name) (g : Checked) (root : Proc) : Result (Assurance r g root) :=
  if h : r.mode = .arbitrary then
    if r.proof.typed then match recover r g root with
      | .ok better => if better.needs then .ok (Assurance.original r h) else .ok better
      | .error _ => .ok (Assurance.original r h)
    else .ok (Assurance.original r h)
  else recover r g root

theorem Assurance.typed (a : Assurance r g root) (values : FrameOccupancy.Composition.Inputs g.records root args)
    (domains : Agrees (pre r a.needs) (represents g.records r.proof.src.types) args)
    (run : Exact.Produces p (Exact.delivered p g) name args m h true out n k) :
    r.proof.accepts (represents g.records r.proof.src.types) out :=
  a.establishes structural values domains run

end Vive.Compiler.Correspondence.Lexical.Owned.Results.Physical
