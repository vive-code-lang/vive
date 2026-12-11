-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Origins.Tokens.Tree
import ViveProofs.Inference.Origins.Header

/-! Each lexical edge connects an occurrence and a binding with the same spelling, both present in the given token stream. -/
namespace ViveProofs.Inference.Origins.Tokens

open Vive.Surface Vive.Surface.Elaboration
open ViveProofs.Parser (Reads reads_bind)
open ViveProofs.Effects.Generation (Relates)

theorem Term.operand (v : Term ts e) : ∀ x ∈ operands e, Term ts x := by
  cases v <;> simp [operands, *] <;> assumption

theorem expression (h : Expression bs e k tok) (all : Term ts e) (env : Held ts bs) : Pair ts k tok := by
  induction h with
  | name visible =>
    cases all with
    | reference src => exact env.lookup src visible
    | qualified _ _ notName =>
      have binder := env _ (List.mem_of_find?_eq_some visible)
      have hit := List.find?_some visible
      have same := eq_of_beq hit
      dsimp only at same
      exact (notName (same ▸ binder.2)).elim
  | operand m _ ih => exact ih (all.operand _ m) env
  | declaration m t _ =>
    cases all with
    | matchValue _ names _ => exact (names _ m _ (Array.mem_toList.mpr t)).self
  | arm m _ ih =>
    cases all with
    | matchValue _ names arms => exact ih (arms _ m) (env.addMany (names _ m))

theorem Action.operand (v : Action ts st) : ∀ e ∈ inputs st, Term ts e := by
  cases v <;> simp [inputs,Term.name, *]

private theorem kept (h : Held ts bs.toList) : Held ts (namedBindings bs) :=
  fun _ m => h _ (List.mem_filter.mp m).1

theorem Action.names (v : Action ts st) : Held ts (declarations st) := by
  cases v
  case unpack names _ => exact kept names
  case patternBind names _ _ => exact kept names
  case matchValue _ names _ =>
    intro tok mem
    obtain ⟨arm,seen,h⟩ := List.mem_flatMap.mp mem
    exact kept (names _ (Array.mem_toList.mp seen)) _ h
  all_goals simp [Held,declarations, *]

theorem Action.after (v : Action ts st) (bs : Held ts env) : Held ts (nextScope env st) := by
  cases v <;> first | exact bs | exact bs.add (by assumption) | exact bs.addMany (by assumption)

theorem Action.nested (v : Action ts st) (env : Held ts bs) (m : (scope_,ys) ∈ scopes bs st) :
    Held ts scope_ ∧ Body ts ys := by
  cases v <;> simp only [scopes,List.mem_cons,List.not_mem_nil,or_false] at m <;> try contradiction
  case matchValue _ names arms =>
    obtain ⟨arm,mem,eq⟩ := List.mem_map.mp m
    cases eq
    exact ⟨env.addMany (names _ (Array.mem_toList.mp mem)),arms _ (Array.mem_toList.mp mem)⟩
  case branch _ yes no =>
    rcases m with m|m <;> cases m
    · exact ⟨env,yes⟩
    · exact ⟨env,no⟩
  case count name _ body =>
    cases m
    exact ⟨env.add name,body⟩
  all_goals cases m; exact ⟨env,by assumption⟩

theorem Action.launch (v : Action ts (.bind n none (.propagate op (.spawn target #[.ret site (some e)])))) :
    Present ts n ∧ Term ts e := by
  cases v with
  | bind name arg =>
    cases arg with
    | propagate task =>
      cases task with
      | spawn body =>
        cases body (.ret site (some e)) (by simp) with
        | ret val => exact ⟨name,val⟩

theorem block_pair (e : Block bs xs k t) (body : BodyList ts xs) (env : Held ts bs) : Pair ts k t := by
  let cmd := fun bs s k t (_ : Statement bs s k t) => Action ts s → Held ts bs → Pair ts k t
  let seq := fun bs xs k t (_ : Block bs xs k t) => BodyList ts xs → Held ts bs → Pair ts k t
  refine Block.rec (motive_1 := cmd) (motive_2 := seq) ?_ ?_ ?_ ?_ ?_ ?_ e body env
  all_goals simp only [cmd,seq]; intros
  · rename_i mem expr all scope_
    exact expression expr (all.operand _ mem) scope_
  · rename_i mem all _
    exact (all.names _ mem).self
  · rename_i mem _ ih all scope_
    obtain ⟨valid,sub⟩ := all.nested scope_ mem
    exact ih sub.list valid
  · rename_i task all scope_
    exact expression task all.launch.2 (scope_.add all.launch.1)
  · rename_i ih xs env
    exact ih (xs _ (.head _)) env
  · rename_i ih xs env
    exact ih (fun _ mem => xs _ (.tail _ mem)) ((xs _ (.head _)).after env)

def Form (ts : Array Token) (fn : FunctionDecl) :=
  Held ts (written fn) ∧ ∀ b, fn.body = .statements b → Body ts b

theorem Form.pair (f : Form ts fn) (p : Source (written fn) fn k t) : Pair ts k t := by
  cases p with
  | parameter loc => exact (f.1 t loc).self
  | body src path => exact block_pair path (f.2 _ src).list (fun _ m => f.1 _ (List.mem_reverse.mp m))

end ViveProofs.Inference.Origins.Tokens
