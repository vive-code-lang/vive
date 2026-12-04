-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Surface.Layout.Positions.Packing
import ViveProofs.Surface.Layout.Positions.Arguments

/-! The actual aggregate constructors produce exactly the concatenated
    or tagged and padded operands of their evaluated arguments. -/
namespace ViveProofs.Surface.Layout.Positions
open Vive.Surface Vive.Surface.Layout

open Vive.Surface.Lowering
open Aggregate (arguments recordValue alternativeValue taggedWords fieldValue?)

def vector (ctx : Context) (ty : Ty) (xs : Array String) := Value.ofOperands xs (kindOf ctx.types ty)

def tagged (c : Context) (ty : Ty) (ord : Nat) (xs : Array String) :=
  vector c ty (taggedWords (c.types.width ty) ord xs)

private theorem arguments_vector (eval : Eval) (pack : Array String → α) :
    Parser.Reads ((arguments eval args c) >>= fun xs => pure (pack xs)) s v t ↔
      ∃ vs, Evaluates c eval args.toList s vs t ∧ pack (joined vs) = v := by
  rw [Parser.reads_bind]
  simp only [Parser.reads_pure]
  constructor
  · rintro ⟨xs,u,h,eq,rfl⟩
    obtain ⟨vs,seq,rfl⟩ := (arguments_iff _).mp h
    exact ⟨vs,seq,eq⟩
  · rintro ⟨vs,seq,eq⟩
    exact ⟨_,t,(arguments_iff _).mpr ⟨vs,seq,rfl⟩,eq,rfl⟩

theorem record_value (eval : Eval) : Produces c (recordValue eval ty args) s v t ↔
    ∃ vs, Evaluates c eval args.toList s vs t ∧ vector c ty (joined vs) = v :=
  arguments_vector eval _

theorem alternative_value (eval : Eval) : Produces c (alternativeValue eval ty ord args) s v t ↔
    ∃ vs, Evaluates c eval args.toList s vs t ∧ tagged c ty ord (joined vs) = v :=
  arguments_vector eval _

theorem alternative_encoded {c : Context} {args : Array Expr} {ord : Nat} (h : Representation.Certified c.types) (kind : c.types.isOutcome ty)
    (arm : (c.types.alternatives ty)[ord]? = some row) (values : Evaluates c eval args.toList s vs t)
    (fit : Segments c.types (numbered row.2).toList (chunks vs)) :
    ∃ v, Produces c (alternativeValue eval ty ord args) s v t ∧
      Encoding c.types ty (branch c.types ord row) (chunks vs) v.operands := by
  refine ⟨_,(alternative_value eval).mpr ⟨vs,values,rfl⟩,?_⟩
  unfold tagged vector
  rw [operands _ _ (by simp [taggedWords];omega)]
  exact encoding h kind arm fit

private theorem nonempty (live : vs ≠ []) : 0 < (joined vs).size := by
  cases vs with
  | nil => contradiction
  | cons x xs => simp [joined_cons,Value.operands];omega

theorem record_encoded {c : Context} {args : Array Expr} (h : Representation.Certified c.types) (row : c.types.records[k]? = some fs)
    (copy : c.types.ownerCount (.named k) = 0) (live : vs ≠ []) (values : Evaluates c eval args.toList s vs t)
    (fit : Segments c.types fs.toList (chunks vs)) :
    ∃ v, Produces c (recordValue eval (.named k) args) s v t ∧
      v.operands = joined vs ∧ v.operands.size = c.types.width (.named k) ∧
        ∀ i : Nat, ∀ f, (recordFields c.types (.named k))[i]? = some f →
          ∃ part, (chunks vs)[i]? = some part ∧ (f.select v.operands).toList = part := by
  refine ⟨_,(record_value eval).mpr ⟨vs,values,rfl⟩,?_⟩
  unfold vector
  rw [operands _ _ (nonempty live)]
  refine ⟨rfl,?_,?_⟩
  · rw [copyable_width h row copy]
    exact fit.width
  have fields_ : c.types.fields (.named k) = fs := by
    rw [TypeEnv.fields,Std.HashMap.getD_eq_getD_getElem?,row];rfl
  rw [←fields_] at fit
  exact fun i f hit => fit.record hit

end ViveProofs.Surface.Layout.Positions
