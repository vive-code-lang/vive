-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.Owned.Exact.Ahead
import Vive.Compiler.Correspondence.Lexical.Owned.Exact.Recorded
import Vive.Compiler.Correspondence.Lexical.Owned.Exact.Details

/-! Recover the sequence of public source requests in an actual
invocation and its lexical helper derivations, with final state. -/
namespace Vive.Compiler.Correspondence.Lexical.Owned.Exact
open Core Reference
open Marked (Observes Exchange)
variable {g : Checked} {ctx : Session g σ} {prog : Program}

def Program.environment (prog : Program) (ctx : Session g σ) :=
  replies prog.contracts (External g ctx.policy ctx.oracle)

abbrev Evaluation (prog : Program) (ctx : Session g σ) := Runs prog (prog.environment ctx)

@[simp] theorem Program.empty (prog : Program) : prog.history [] = [] := rfl

@[simp] theorem Program.replied (p : Program) (r : List Exchange) :
    p.history (r ++ [answer n args b raw]) = p.history r ++ [answer n args b (p.publicSlots n raw)] := by
  simp [history,project,responses,answer,publicSlots]

@[simp] theorem Program.replaced (p : Program) (r : List Exchange) :
    p.history (r ++ [Exchange.item i x y s out]) = p.history r ++ [Exchange.item i x y s out] := by
  have eq : (entire 2).project #[out.slots[x]!,out.slots[y]!] = #[out.slots[x]!,out.slots[y]!] := entire_project _
  simp [history,project,Exchange.item,responses,eq]

@[simp] theorem Program.compared (p : Program) (r : List Exchange) :
    p.history (r ++ [Exchange.textEq x y b]) = p.history r ++ [Exchange.textEq x y b] := by
  simp only [history,List.map_append,List.map_cons,List.map_nil]
  rfl

@[simp] theorem Program.released (p : Program) (r : List Exchange) :
    p.history (r ++ [Exchange.release v]) = p.history r ++ [Exchange.release v] := by
  simp only [history,List.map_append,List.map_cons,List.map_nil]
  rfl

theorem Family.local_ (family : Family prog g) (lookup : Machine.findProc g name = .ok q)
    (own : (prog.definition name).isSome) : Nonempty (Member prog g name q) :=
  family.covered (by simpa using Provider.resolved lookup) own

theorem Family.outside (family : Family prog g) (lookup : Machine.findProc g name = .ok q)
    (leaf : q.decl.nativeLeaf = some fn) : prog.definition name = none := by
  cases a : prog.definition name
  · rfl
  · obtain ⟨member⟩ := family.local_ lookup (by simp [a])
    have := member.internal
    simp [leaf] at this

abbrev EvaluationTree (prog : Program) (ctx : Session g σ) := RecordsOf prog (prog.environment ctx)

private theorem Family.helper (family : Family prog g) (lookup : Machine.findProc g name = .ok q)
    (local_ : q.decl.nativeLeaf.isSome = false)
    (seen : Marked.History g ctx.policy ctx.oracle q 0 (entrySlots q actual) m h events bit out n k)
    (found : Member prog g name q → EvaluationTree prog ctx name actual [] m h bit (prog.publicSlots name out) n k (prog.visibleTree body)) :
    EvaluationTree prog ctx name actual [] m h bit (prog.publicSlots name out) n k (prog.nested name body) := by
  cases a : prog.definition name <;> simp only [Program.nested,a,Option.isSome_some,Option.isSome_none,Bool.false_eq_true,if_false,if_true]
  · exact ⟨_,.external a ⟨_,.worker lookup local_ seen.execution,rfl⟩⟩
  · obtain ⟨member⟩ := family.local_ lookup (by simp [a])
    exact found member

private theorem Family.native (family : Family prog g) (lookup : Machine.findProc g name = .ok q)
    (leaf : q.decl.nativeLeaf = some fn) (reply : ctx.oracle fn actual m h out k) :
    EvaluationTree prog ctx name actual [] m h out.ok (prog.publicSlots name out.slots) out.mem k .external :=
  ⟨_,.external (family.outside lookup leaf) ⟨_,.native lookup leaf reply,rfl⟩⟩

theorem Family.backwardTree (family : Family prog g) {seen : Observes g ctx.policy ctx.oracle q pc s m h trace point n k}
    (info : Details seen tree) (done : point = .returned ok out) (member : Member prog g name q)
    (past : Running ctx q args pc s m h prior) :
    EvaluationTree prog ctx name args (prog.history prior) m h ok (prog.publicSlots name out) n k (prog.visibleTree tree) := by
  induction info generalizing ok out name args prior with
  | ret fetch => cases done; exact ⟨_,.done (member.finished family.aligned past fetch)⟩
  | jump fetch _ ih => exact ih done member (past.jump fetch)
  | denied fetch pre _ _ =>
    cases member.instruction fetch with
    | primitive check => simp [ordinary,Typed.direct] at check
    | call _ => cases pre
  | op fetch ran _ ih =>
    have next := ih done member (past.step fetch ran)
    cases member.instruction fetch with
    | call _ => contradiction
    | item diff =>
      obtain ⟨effect,same⟩ := Marked.Exchange.replace_of_run diff ran
      simp [Marked.effects,Marked.interactions,Marked.items,Marked.releases,Marked.releaseAt,same] at next ⊢
      exact RecordsOf.item (member.replaced family.aligned past fetch) effect next
    | text =>
      obtain ⟨bit,_,same⟩ := Marked.comparedText ran
      simp [Marked.effects,Marked.interactions,Marked.releases,Marked.releaseAt,same] at next ⊢
      exact RecordsOf.text (member.compared family.aligned past fetch) bit next
    | primitive ok =>
      cases changed (primitive ok) past.reached.inert ran with
      | silent _ no eq => simpa [no,eq] using next
      | release mark live events mem =>
        simp [events,mem] at next ⊢
        exact RecordsOf.release (member.dropped family.aligned past fetch mark live) next
      | text => simp [ordinary,isText] at ok
  | call fetch prep found local_ body _ sub tail =>
    rw [Program.visible_call]
    refine RecordsOf.call (member.invoked family.aligned past fetch prep found)
      (family.helper found local_ body.observation (fun child => sub rfl child (past.child fetch prep found local_))) ?_
    simpa using tail done member (past.call fetch prep found local_ body.observation)
  | native fetch prep found leaf reply _ ih =>
    rw [Program.visible_call,Program.nested_external]
    refine RecordsOf.call (member.invoked family.aligned past fetch prep found) (family.native found leaf reply) ?_
    simpa using ih done member (past.native fetch prep found leaf reply)

theorem Family.backwardAt (family : Family prog g) (seen : Observes g ctx.policy ctx.oracle q pc s m h trace point n k)
    (done : point = .returned ok out) (member : Member prog g name q) (past : Running ctx q args pc s m h prior) :
    Evaluation prog ctx name args (prog.history prior) m h ok (prog.publicSlots name out) n k := by
  cases done
  obtain ⟨_,info⟩ := recorded seen
  obtain ⟨result,_⟩ := family.backwardTree info rfl member past
  exact result

end Vive.Compiler.Correspondence.Lexical.Owned.Exact
