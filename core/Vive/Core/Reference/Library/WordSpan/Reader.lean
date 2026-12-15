-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordSpan.Actions
import Vive.Core.Reference.Library.WordSpan.Scheme

/-! The same worker certificate establishes the contract for
    direct selection and a forwarding call. No ordering hypothesis
    is required of the input span. -/
namespace Vive.Core.Reference.Library.WordSpan

open Adapter
private def paths (l : Loop) (q : Operation) (p : Checked) : Flow.Flexible (scheme l q) p where
  all := [.start,.loop .done,.loop (.more false),.loop (.more true)]
  covers := by rintro (_ | (_ | (_ | _))) <;> decide
  reader k := {primitive := primitive q k,compare := compare q k,calculate := calculate q k}
  sound := sound l q

private def worker (l : Loop) (q : Operation) (h : VacantLocals proc l.locals) (c : Flow.Proof (scheme l q).invariant p proc) :
    Worker p proc q where
  cost := ⟨c.rate*2,c.rate⟩
  executes r := by
    change Returns p r.policy (c.rate*2+c.rate*r.xs.size) (Machine.frame proc (args q r)) r.mem
      (ok q (answer q r)) (out q r (answer q r)) r.mem
    have start : (env q .start r).slots (input q) = args q r := by cases q <;> rfl
    rw [Machine.frame,←start,←Env.enter _ _ h,←initial,show c.rate*2+c.rate*r.xs.size = c.rate*(r.xs.size+2) by
      rw [Nat.mul_add,Nat.add_comm]]
    have run := c.runs ⟨.start,r⟩
    cases q <;> exact run
private def header? (proc : CheckedProc) : Option Loop := do
  for i in [:proc.code.size] do
    if let some (.jump n) := proc.code[i]? then
      if n < i then
        if let some (.step (.cmp .lt (.reg idx) (.reg len)) _ _) := proc.code[n]? then
          return ⟨n,proc.decl.locals.length,idx,len⟩
  none

def raw? (q : Operation) (p : Checked) (proc : CheckedProc) : Option (Worker p proc q) := do
  let l ← header? proc
  if h : VacantLocals proc l.locals then (Flow.Flexible.certify? (paths l q p) proc).map (worker l q h) else none

namespace Public
private def success (q : Operation) (r : Request) := (answer q r).isSome
private abbrev Input (q : Operation) (b : Bool) := Sample (success q) b
private def scalars (q : Operation) (x : Input q b) : Env Mark Unit where
  scalar
    | .key => x.val.key
    | _ => ((answer q x.val).getD 0).toUInt64
  object _ := .span x.val.xs
  policy := x.val.policy
  memory _ := x.val.mem
  units := x.val.xs.size
private abbrev env (q : Operation) (x : Input q b) := (scalars q x).structured
private def output (q : Operation) (b : Bool) : Frame :=
  public_ q (if q = .find then foundSlot (if b then some .acc else none)
    else if b then reg .acc else .vacant)
private def pattern (q : Operation) (kind : Output) (b : Bool) : Pattern Mark Object :=
  match kind with
  | .value => ⟨input q,q == .find || b,output q b,0⟩
  | .tagIndex =>
    ⟨#[span,reg .key,.vacant,.vacant],q == .find || b,
      #[span,reg .key,lit (if b then 1 else 0),if b then reg .acc else lit 0],0⟩

private theorem meaning (q : Operation) (kind : Output) (b : Bool) (x : Input q b) :
    (pattern q kind b).eval (env q x) = kind.claim q x.val := by
  have good : (answer q x.val).isSome = b := x.property
  cases kind <;> simp only [pattern,Pattern.eval,Output.claim,spec,env,scalars]
  all_goals cases eq : answer q x.val <;> rw [eq] at good <;> cases good <;> cases q <;> rfl

def forward (q : Operation) (p : Checked) (kind : Output) : Cases (kind.claim q) Bool Mark Object p where
  all := [false,true]
  covers := by intro k; cases k <;> decide
  classify := success q
  world _ := env q
  pattern := pattern q kind
  meaning := meaning q kind
  reader b := {
    primitive := structured? (scalars q)
    worker := (pattern q .value b).worker Subtype.val (meaning q .value b) (raw? q p) }
end Public

def certify? (p : Checked) (proc : CheckedProc) : Option (Certificate p proc) :=
  match h : entry? proc with
  | none => none
  | some (q,.value) => (raw? q p proc <|> (Public.forward q p .value).certify? proc).map (Certificate.mk _ _ h)
  | some (q,.tagIndex) => ((Public.forward q p .tagIndex).certify? proc).map (Certificate.mk _ _ h)

end Vive.Core.Reference.Library.WordSpan
