-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Objects.Argument
import Vive.Core.Native.ObjectC.Machine.Object
import ViveProofs.Renderer.Plain.Block

namespace ViveProofs.Renderer.Objects
open Vive Core Reference Native ObjectC.Machine
open C.Objects.Machine (project address ctype Block)
open Arithmetic (InRange meaning meaning_range eval_eq)
variable {ctx : Scope} {c : Cells} {s : Slots} {m : Memory} {op : IntOp} {a b n : Int}

def resultOf (dst : Nat) (domain : IntDomain) (s : Slots) (m : Memory) : Option Int → Effect
  | none => ⟨false,s,m⟩
  | some n => ⟨true,s.set! dst (some (integerValue domain (intWord n))),m⟩

theorem right_domain (ctx : Scope) (op : IntOp) (y : Arg) :
    op.rightRep = ctx.rightStorage op y ∨ op.rightRep = IntDomain.word.rep := by
  by_cases count : op.fn.shifts <;> simp [IntOp.rightRep,Scope.rightStorage,count]

theorem resolveInteger {P Q : Int → Prop} (valid : ScalarC.Workers.ValidDomain op.dst)
    (ran : runOp policy s m (.scalar dst (.integer op x y)) = .ok out)
    (lhs : ∀ w, readInteger s x = .ok w → ∃ a, w = intWord a ∧ InRange op.src a ∧ P a)
    (rhs : ∀ w, readInteger s y = .ok w → ∃ b, w = intWord b ∧ InRange op.rightRep b ∧ Q b) :
    ∃ a b, out = resultOf dst op.dst s m (meaning op a b) ∧ P a ∧ Q b := by
  cases left : readInteger s x with
  | error => simp [runOp,scalarResult,left,bind,Except.bind] at ran
  | ok u =>
    cases right : readInteger s y with
    | error => simp [runOp,scalarResult,left,right,bind,Except.bind] at ran
    | ok v =>
      obtain ⟨a,rfl,ha,l⟩ := lhs u left
      obtain ⟨b,rfl,hb,r⟩ := rhs v right
      refine ⟨a,b,?_,l,r⟩
      cases eq : meaning op a b <;>
        simpa [resultOf,runOp,scalarResult,left,right,eval_eq op a b valid ha hb,eq,bind,Except.bind,pure,Except.pure] using ran.symm

private theorem resolve (st : Match ctx base m s c) (types : IntTypes ctx op x y dst k)
    (args : ctx.homes.operands x y dst = some h)
    (ran : runOp policy s m (.scalar dst (.integer op x y)) = .ok out) :
    let reads := fun get a b =>
      Renderer.Eval get (.cast (.fixed op.src) h.left) (.fixed op.src) a ∧
      Renderer.Eval get (.cast (.fixed op.rightRep) h.right) (.fixed op.rightRep) b
    ∃ a b, out = resultOf dst op.dst s m (meaning op a b) ∧
      reads (inner ctx c op.dst.rep) a b ∧ reads (C.Objects.Machine.lookup ctx.vars c) a b := by
  obtain ⟨lx,ry,_⟩ := operands args
  obtain ⟨a,b,eq,⟨x₁,x₂⟩,y₁,y₂⟩ := resolveInteger types.1 ran
    (fun _ h => argument st types.2.1 lx h op.dst.rep (.inl rfl))
    (fun _ h => argument st types.2.2.1 ry h op.dst.rep (right_domain ctx op y))
  exact ⟨a,b,eq,⟨x₂,y₂⟩,x₁,y₁⟩

theorem zeroDivisor (bad : ZeroDivisor op y)
    (ran : runOp policy s m (.scalar dst (.integer op x y)) = .ok out) : out = ⟨false,s,m⟩ := by
  have zero : op.src.decode 0 = 0 := by
    generalize op.src = r
    obtain ⟨sign,width⟩ := r
    cases sign <;> cases width <;> decide
  obtain ⟨rfl,kind⟩ := bad
  have cases_ : op.fn = .div ∨ op.fn = .rem := by split at kind <;> simp_all
  have lit : readInteger s (.lit 0) = .ok 0 := rfl
  cases a : readInteger s x <;> rcases cases_ with kind | kind <;>
    simp [runOp,scalarResult,a,lit,IntOp.eval,kind,zero,bind,Except.bind,pure,Except.pure] at ran
  all_goals exact ran.symm

theorem output (h : (ctype k).Fits n) : Normal k (intWord n) := by
  cases k with
  | flag => rcases (boolean_fits n).mp h with e|e <;> subst n <;> decide
  | integer r =>
    unfold Normal
    rw [ctype,ObjectC.interpreted,Arithmetic.decode_exact r n h]

theorem updatedInteger (st : Match ctx base m s c) (cell : ctx.cell k dst) (name : ctx.home dst = some p)
    (typed : (ctype k).Fits n) (fit : InRange domain.rep n) :
    Match ctx base m (s.set! dst (some (integerValue domain (intWord n)))) (c.set! dst (some (.number (intWord n)))) := by
  apply st.updated (Scope.bound name)
  rw [cell.1]
  exact .number (carrier (Workers.stored fit).1) (output typed)

theorem commonType (cond_ : op.fn == .cast ∨ op.src = op.dst.rep) : op.fn ≠ .cast → op.src = op.dst.rep := by
  rcases cond_ with cast | same
  · cases h : op.fn <;> simp +decide [h] at cast ⊢
  · exact fun _ => same

/-- Execution of parsed checked builtins in their temporary scope and
    plain expressions in their containing block, sharing the complete
    worker state with the object accesses. -/
theorem integer (h : Match ctx base m s c) (rule : Integral ctx op x y dst yes no block)
    (ran : runOp policy s m (.scalar dst (.integer op x y)) = .ok out) :
    Follows ctx base m c (some dst) out yes no (block.eval ctx.vars c m.regions base) := by
  cases rule with
  | zero bad =>
    cases zeroDivisor bad ran
    exact ⟨_,rfl,h,id,.same⟩
  | checked types same cert =>
    obtain ⟨a,b,rfl,⟨left,right⟩,_⟩ := resolve h types cert.inputs ran
    have target := (operands cert.inputs).2.2
    have cell := types.2.2.2.1
    have writes := writable (c := c) cell types.2.2.2.2 target
    let ready : Reads (project ctx.vars c) (address ctx.vars) cert.args op.src op.rightRep op.dst.rep a b := ⟨left,right,writes⟩
    have done := block_correct (yes := yes) (no := no) cert.selected (commonType same) types.1 ready
    rw [←Option.some.inj cert.parsed] at done
    simp only [Block.eval,C.Objects.Machine.fragment,done,bind,Option.bind,pure,Option.pure_def]
    cases eq : meaning op a b with
    | none =>
      simp only [finish,C.Objects.Machine.restored]
      exact ⟨_,rfl,h,id,.same⟩
    | some value =>
      have fit := meaning_range types.1 eq
      rw [finish,written,position target,C.Objects.Machine.replaced]
      exact ⟨_,rfl,updatedInteger h cell target fit fit,id,.set trivial⟩
  | @plain args rhs types shape home expr =>
    obtain ⟨a,b,rfl,_,⟨left,right⟩⟩ := resolve h types home ran
    obtain ⟨value,eq,v,read,result⟩ := Plain.evaluates (t := ctype (physicalType op)) expr shape
      (by intro hc; simp [physicalType,hc,ctype]) left right
    have fit := meaning_range types.1 eq
    have type := convert_range (ctype (physicalType op)) v.val
    rw [result] at type
    have target := (operands home).2.2
    have cell := types.2.2.2.1
    rw [eq]
    refine ⟨_,?_,updatedInteger h cell target type fit,id,.set trivial⟩
    simp [resultOf,Block.eval,C.Objects.Machine.put,read,Scope.typeAt cell target,C.Objects.Machine.converted,
      result,h.set target]

end ViveProofs.Renderer.Objects
