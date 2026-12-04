-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.Termination.Symbolic.Stores
import Vive.Compiler.Correspondence.Lexical.Termination.Symbolic.Profiles

/-! A successful loop condition identifies the initially present operands.
    Symbolic updates determine their values at each recurrent exit,
    where the enclosing bindings still occupy their original positions. -/
namespace Vive.Compiler.Correspondence.Lexical
namespace Termination
namespace Symbolic
def first (s : Scope) (k : Binding) := lane (fetch s k) 0

theorem starts {s : Scope} (hit : s.lookup k = some [x]) : first s k = x := by simp [first,fetch,hit,lane]

def blank : Environment := fun _ => .any
def indexed (e : Environment) (k : Binding) (i : Nat) := e.add k (.atom (some (.input i)))

theorem Fits.index (h : Fits v e s) (found : s.lookup k = some [v i]) : Fits v (indexed e k i) s := by
  intro n xs hit
  by_cases eq : n = k
  · subst n
    cases Option.some.inj (found.symm.trans hit)
    simp only [indexed,Environment.add,if_true]
    exact .cons (Word.term rfl) .nil
  · simpa [indexed,Environment.add,eq] using h hit

def seen (env : Environment) (k : Binding) := (env k).cell 0

theorem evaluated (h : Fits v env s) (present : ∃ ws, s.lookup k = some ws) (term : seen env k = some t) : first s k = t.eval v := by
  obtain ⟨ws,hit⟩ := present
  simp [first,fetch,lane,hit,(h hit).value term]

theorem compared {e : Scalar} (cmp : stripped e = .compare .less a b false) (lhs : stripped a = .var lo)
    (rhs : stripped b = .var hi) (test : (e.eval s).Run tr (some 1)) :
    ∃ x y, s.lookup lo = some [x] ∧ s.lookup hi = some [y] ∧ x.toNat < y.toNat := by
  obtain ⟨_,val⟩ := packet test
  obtain ⟨_,orig⟩ := strip val
  rw [cmp,Scalar.value] at orig
  obtain ⟨x,_,_,left_,rest,_⟩ := (Computation.run_thenSome ..).mp orig
  obtain ⟨y,_,_,right_,end_,_⟩ := (Computation.run_thenSome ..).mp rest
  have eq : comparison false .less x y = 1 := (List.cons.inj (Option.some.inj (result end_))).1
  exact ⟨x,y,read_binding lhs left_,read_binding rhs right_,by simpa [comparison,Core.IR.WordRelation.holds,boolWord] using eq⟩

private def off (body : Block) (key : Binding) :=
  ∀ t ∈ (followBody (indexed blank key 0) body).final, seen t.2 key = some (.lit 0)
private instance : Decidable (off body k) := by unfold off; infer_instance

private theorem disabled {e : Scalar} (load : stripped e = .var k) (changed : off body k) : Descent (iteration e body.run) := by
  apply Descent.rank (fun s => (first s k).toNat)
  intro s log out step
  obtain ⟨_,_,h,go⟩ := entered step
  have found := read_binding load h
  obtain ⟨again,next⟩ := continues go
  let before : Inputs := fun _ => 1
  have scope : Fits before (indexed blank k 0) s := Fits.index Fits.empty found
  obtain ⟨f,hit,ok⟩ := (followBody _ body).covers scope next
  have end_ := evaluated ok (kept next found) (changed _ hit)
  rw [end_,starts found]
  decide

def once? (e : Scalar) (body : Block) : Option (PLift (Descent (iteration e body.run))) :=
  match hit : stripped e with
  | .var key => if h : off body key then some ⟨disabled hit h⟩ else none
  | _ => none

end Symbolic

end Termination

end Vive.Compiler.Correspondence.Lexical
