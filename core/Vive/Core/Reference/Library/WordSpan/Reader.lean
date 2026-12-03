-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordSpan.Actions
import Vive.Core.Reference.Library.WordSpan.Scheme

/-! The same worker certificate establishes the contract for
    direct selection and a forwarding call. No ordering hypothesis
    is required of the input span. -/
namespace Vive.Core.Reference.Library.WordSpan

open Adapter
private def paths (q : Operation) (p : Checked) : Flow.Flexible (scheme q) p where
  all := [.start,.loop .done,.loop (.more false),.loop (.more true)]
  covers := by rintro (_ | (_ | (_ | _))) <;> decide
  reader k := {primitive := primitive q k,compare := compare q k,calculate := calculate q k}
  sound := sound q

private def worker (q : Operation) (h : VacantLocals proc q.locals) (c : Flow.Proof (scheme q).invariant p proc) :
    Worker p proc q where
  cost := ⟨c.rate*2,c.rate⟩
  executes r := by
    change Returns p r.policy (c.rate*2+c.rate*r.xs.size) (Machine.frame proc (args q r)) r.mem
      (ok q (answer q r)) (out q r (answer q r)) r.mem
    rw [Machine.frame,entry_vacant_locals h,←initial,show c.rate*2+c.rate*r.xs.size = c.rate*(r.xs.size+2) by
      rw [Nat.mul_add,Nat.add_comm]]
    have run := c.runs ⟨.start,r⟩
    cases q <;> exact run
def raw? (q : Operation) (p : Checked) (proc : CheckedProc) : Option (Worker p proc q) :=
  if h : VacantLocals proc q.locals then (Flow.Flexible.certify? (paths q p) proc).map (worker q h) else none

namespace Public
private def success (q : Operation) (r : Request) := (answer q r).isSome
private abbrev Input (q : Operation) (b : Bool) := Sample (success q) b
private def env (q : Operation) (x : Input q b) : Env Mark Unit where
  scalar
    | .key => x.val.key
    | _ => ((answer q x.val).getD 0).toUInt64
  object _ := .span x.val.xs
  policy := x.val.policy
  memory _ := x.val.mem
  units := x.val.xs.size
private def output (q : Operation) (b : Bool) : Frame :=
  if q = .find then public_ q (lit (if b then 1 else 0)) (if b then reg .acc else lit 0)
  else public_ q (if b then reg .acc else .vacant) .vacant
private def pattern (q : Operation) (b : Bool) : Pattern Mark Unit :=
  ⟨input q,q == .find || b,output q b,0⟩

private theorem before (x : Input q b) : (env q x).slots (input q) = args q x.val := by cases q <;> rfl
private theorem after (x : Input q b) : (env q x).slots (output q b) = out q x.val (answer q x.val) := by
  have good : (answer q x.val).isSome = b := x.property
  unfold env
  cases s : answer q x.val <;> rw [s] at good
  all_goals cases good; cases q <;> rfl

private theorem accepted (x : Input q b) : ok q (answer q x.val) = (q == .find || b) :=
  congrArg (fun k => q == .find || k) x.property

private theorem meaning (q : Operation) (b : Bool) (x : Input q b) :
    (pattern q b).eval (env q x) = spec q x.val := by
  unfold pattern Pattern.eval spec
  simp only [before,after,accepted]; rfl

private def summary (q : Operation) (b : Bool) (c : Worker p proc q) :
    Summary (env q (b := b)) p (entry (env q) proc (input q)) m :=
  ⟨q == .find || b,output q b,m,c.cost,false,fun x => by
    have run := c.executes x.val
    change Returns p x.val.policy _ (Machine.frame proc (args q x.val)) _ (ok q (answer q x.val)) (out q x.val (answer q x.val)) _ at run
    rw [←before x,←after x,accepted x] at run
    exact run,by intro h; contradiction⟩
def forward (q : Operation) (p : Checked) : Cases (spec q) Bool Mark Unit p where
  all := [false,true]
  covers := by intro k; cases k <;> decide
  classify := success q
  world _ := env q
  pattern := pattern q
  meaning := meaning q
  reader b := { worker := fun proc f _ => do
    if h : f = input q then
      let c ← raw? q p proc
      return h ▸ summary q b c
    none }
end Public

def certify? (p : Checked) (proc : CheckedProc) (q : Operation) : Option (Certificate p proc q) :=
  if h : q.shape proc then (raw? q p proc <|> (Public.forward q p).certify? proc).map (Certificate.mk h) else none

end Vive.Core.Reference.Library.WordSpan
