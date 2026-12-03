-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Rotation.Stores

/-! Execution of the specialized C prefix with every physical
    assignment and both control transfers. -/
namespace ViveProofs.Renderer.Rotation
open Vive.C.Scalar (Expr Store Address Place Exit)
open Vive.C.Scalar.Rotation (state source amount start int shifted projections prelude Body)
open Vive.Core.MaskedRotate (Run)
open Unsigned (U)
variable {run : Run} {ps : Dests} {addr : Address} {s : Store} {x n : UInt64}

def Dests.rows (ps : Dests) (run : Run) :=
  projections run.width run.leftFirst ps.first.place ps.complement.place ps.second.place ps.join.place

theorem Dests.writes (can : ps.ready addr s) (sep : ps.apart addr) :
    let vars := Setup.initial run.width run.leftFirst x n
    let last_ := ps.prior addr s (values run x n)
    Vive.C.Scalar.execute addr (ps.rows run) f (state s vars) = f (state last_ vars) ∧ ps.ready addr last_ := by
  let d := run.leftFirst
  let w := run.width
  let vars := Setup.initial w d x n
  let v := values run x n
  let s₁ := ps.first.save addr s v.first
  let s₂ := ps.complement.save addr s₁ v.count
  let s₃ := ps.second.save addr s₂ v.second
  have i₁ : ps.first ∈ ps.all := by simp [all]
  have i₂ : ps.complement ∈ ps.all := by simp [all]
  have i₃ : ps.second ∈ ps.all := by simp [all]
  have i₄ : ps.join ∈ ps.all := by simp [all]
  have w₁ : ps.ready addr s₁ := can.after _ i₁
  have w₂ : ps.ready addr s₂ := w₁.after _ i₂
  have w₃ : ps.ready addr s₃ := w₂.after _ i₃
  refine ⟨?_,w₃.after _ i₄⟩
  have prev : ps.first.seen addr s₃ v.first :=
    ((ps.first.fresh addr s v.first).after sep.1).after sep.2
  have count_ : ps.complement.seen addr s₂ v.count := ps.complement.fresh ..
  have next : ps.second.seen addr s₃ v.second := ps.second.fresh ..
  let get := fun store => (state store vars).lookup addr
  let read := fun p => Expr.load (.outer (p : Dest).place)
  have use_ (store) : U (get store) source .u64 x.toNat := rfl
  have cnt : U (get s) start .u32 (Setup.incoming n) := rfl
  have dist : U (get s₁) amount .u64 n.toNat := rfl
  have first : U (get s) (shifted d source start) .u64 v.first.toNat := Intermediate.moved (use_ s) cnt d
  have second : U (get s₁) (.binary .sub (.literal .u64 w.bits) amount) .u64 v.count.toNat := Intermediate.difference dist w
  have third : U (get s₂) (shifted (!d) source (.binary .band (read ps.complement) (int 63))) .u64 v.second.toNat :=
    Intermediate.moved (use_ s₂) (Intermediate.count count_.read) (!d)
  have join := Intermediate.combined (prev.read (vars := vars)) next.read
  unfold rows projections
  rw [execute_cons,Dest.assign first (can _ i₁),execute_cons,Dest.assign second (w₁ _ i₂),execute_cons,
      Dest.assign third (w₂ _ i₃),execute_cons,Dest.assign join (w₃ _ i₄),execute_nil]
  rfl

def Dests.body (ps : Dests) (run : Run) (native_ : Bool) (a b : Expr) : Body :=
  ⟨prelude run.width run.leftFirst native_ a b,ps.rows run,Vive.C.Scalar.Rotation.finish run.width run.leftFirst native_,
   ps.output.place,Vive.C.label run.finish⟩

theorem Dests.commit (small : run.width ≠ .u64) (can : ps.ready addr s) :
    let vars := Setup.initial run.width run.leftFirst x n
    (ps.body run native_ a b).commit run.width addr vars (state s vars) =
      some ⟨Vive.C.label run.finish,ps.output.save addr s (values run x n).result⟩ := by
  have ok := can ps.output (by simp [all])
  simp only [Body.commit,body,show ∀ vars, (state s vars).store = s from fun _ => rfl,Result.agrees run small,
    Option.bind_eq_bind,Option.some_bind,Dest.store ok,Option.pure_def]
  rfl

theorem Dests.effect (small : run.width ≠ .u64) (can : ps.ready addr s) (sep : ps.apart addr)
    (hx : Setup.Param s addr a x) (hn : Setup.Param s addr b n) :
    (ps.body run native_ a b).eval run.width addr s known fallback =
      if Guard.decision run.width run.leftFirst native_ x n known then
        some ⟨Vive.C.label run.finish,ps.final addr s (values run x n)⟩
      else fallback s := by
  simp only [Body.eval,show (ps.body _ _ _ _).start = prelude _ _ _ _ _ from rfl,
    Setup.prepare small hx hn,Guard.chosen small,Option.bind_eq_bind,Option.some_bind]
  cases select_ : Guard.decision run.width run.leftFirst native_ x n known
  · simp
  · simp only [Bool.not_true,Bool.false_eq_true,if_false,if_true]
    let f := (ps.body run native_ a b).commit run.width addr (Setup.initial run.width run.leftFirst x n)
    obtain ⟨calc_,ok⟩ := ps.writes (run := run) (x := x) (n := n) (f := f) can sep
    exact calc_.trans (commit small ok)

end ViveProofs.Renderer.Rotation
