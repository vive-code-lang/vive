-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Views.Affine.Model
import Vive.C.Views.Affine.Span
import Vive.C.Views.Worker.Writes

/-! At each label propagate the exact affine expressions and
    ensure the operands of the preheader stay available. -/
namespace Vive.C.Views.Affine

def revise (vars : Vars) (env : Env) (cmd : Block) : Env := fun i =>
  if cmd.output.bind (number? vars) = some i then
    match cmd with
    | .assign p e _ => if word? vars p = some i then analyze vars env e else none
    | _ => none
  else env i

def written (rs : List Call.Route) (i : Nat) := rs.any fun r => r.writes && r.slot == i
def forget (rs : List Call.Route) (env : Env) : Env := fun i => if written rs i then none else env i

def untouched (g : Guard) (vars : Vars) (b : Block) :=
  ∀ v ∈ g.kept, (v.home vars).isSome ∧ b.output.bind (number? vars) ≠ v.home vars
instance : Decidable (untouched g vars b) := by unfold untouched; infer_instance

def allowed (g : Guard) (vars : Vars) (rs : List Call.Route) :=
  ∀ v ∈ g.kept, (v.home vars).any fun i => !written rs i
instance : Decidable (allowed g vars rs) := by unfold allowed; infer_instance

def Sequence.check (g : Guard) (idx : Nat) (env : Env) : (s : Sequence find w l xs) → Prop
  | .stop _ => env idx = some advanced
  | .jump _ tail => tail.check g idx env
  | .row cold k hot _ _ _ _ tail =>
    Similar g w.vars env (hot.block k) cold ∧ untouched g w.vars (hot.block k) ∧ tail.check g idx (revise w.vars env (hot.block k))
  | .invoke _ _ _ _ child tail => allowed g w.vars child.routes ∧ tail.check g idx (forget child.routes env)

def seqDec (g : Guard) (idx : Nat) (env : Env) (s : Sequence find w l xs) : Decidable (s.check g idx env) :=
  match s with
  | .stop _ => inferInstanceAs (Decidable (env idx = some advanced))
  | .jump _ tail => seqDec g idx env tail
  | .row cold k hot _ _ _ _ tail =>
    let b := hot.block k
    letI := seqDec g idx (revise w.vars env b) tail
    inferInstanceAs (Decidable (Similar g w.vars env b cold ∧ untouched g w.vars b ∧ tail.check g idx (revise w.vars env b)))
  | .invoke _ _ _ _ c tail =>
    letI := seqDec g idx (forget c.routes env) tail
    inferInstanceAs (Decidable (allowed g w.vars c.routes ∧ tail.check g idx (forget c.routes env)))

instance : Decidable (Sequence.check g idx env s) := seqDec g idx env s

def Loop.nonzero (p : Loop) :=
  p.positive || (match p.count with | .number n => n != 0 | _ => false)

def picks (p : Loop) (w : Worker) (at_ dest : String) :=
  (w.fetch at_).any (fun b => decide (Control p.toGuard dest p.exit b))

def Route.shape (r : Route find w p) :=
  if r.pre then picks p w p.fallback r.entry ∧ r.code.last = p.fallback
  else r.entry = p.fallback ∧ picks p w r.code.last r.entry ∧ p.nonzero
instance : Decidable (Route.shape r) := by unfold Route.shape; infer_instance

structure Check (find : Program.Resolver) (w : Worker) (p : Loop) where
  route : Route find w p
  found : route? find w p = some route
  flow : route.shape
  slot : Nat
  cursor : word? w.vars p.cursor = some slot
  lap : route.code.check p.toGuard slot (seed w.vars p.toGuard slot)
  clean : w.vars.all (fun v => !(v.name.startsWith "aff_"))

def check? (find : Program.Resolver) (w : Worker) (p : Loop) : Option (Check find w p) := do
  if path : (route? find w p).isSome then
    let r := (route? find w p).get path
    if idx : (word? w.vars p.cursor).isSome then
      let pos := (word? w.vars p.cursor).get idx
      if ok : r.shape ∧ r.code.check p.toGuard pos (seed w.vars p.toGuard pos) ∧ w.vars.all (fun v => !(v.name.startsWith "aff_")) then
        return ⟨r,(Option.some_get path).symm,ok.1,pos,(Option.some_get idx).symm,ok.2.1,ok.2.2⟩
  none

end Vive.C.Views.Affine
