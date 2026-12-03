-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.Owned.Exact.Signal
import Vive.Compiler.Correspondence.Lexical.Owned.Exact.Grants
import Vive.Compiler.Correspondence.Lexical.Owned.Meaning

/-!
# Lexical executions with public replies

The declared role masks and retained source definitions determine the
next action of each invocation. An initial invocation has no previous
replies. A call to a retained definition starts that definition with
the supplied arguments. Its public reply is appended before the
caller continues. A supplier answers requests to external operations.
-/
namespace Vive.Compiler.Correspondence.Lexical.Owned.Exact
open Core Reference Marked

structure Program extends Owned.Program where
  contracts : Contracts

def Program.plan (p : Program) (name : String) : Option Protocol := do
  let decl ← p.source name
  let body ← (Body.read decl p.records).toOption
  let frame ← (Body.interface decl).toOption
  let roles := loans decl frame
  if roles.isEmpty then return body.script.protocol body.ports 0
  return withGrants roles body.ports 0 body.script

def Program.next (p : Program) (name : String) (args : Slots) (earlier : List Exchange) :=
  (p.plan name).bind fun body => ask p.contracts (p.contracts name) args body earlier

def Program.publicSlots (p : Program) (name : String) (slots : Slots) := (p.contracts name).projection.project slots

def Program.history (p : Program) (xs : List Exchange) := xs.map (project (responses p.contracts))

def answer (name : String) (args : Slots) (ok : Bool) (out : Slots) : Exchange := ⟨.procedure name,args,ok,out⟩

inductive Runs (p : Program) (supplied : Supply σ) :
    String → Slots → List Exchange → Memory → σ → Bool → Slots → Memory → σ → Prop where
  | external (outside : p.source name = none) (run : supplied name args m h ok out n k) :
      Runs p supplied name args [] m h ok out n k
  | done (result : p.next name args prior = some (.returned ok out)) :
      Runs p supplied name args prior m h ok out m h
  | call (request : p.next name args prior = some (.request (.procedure target) actual))
      (child : Runs p supplied target actual [] m h edge response next u)
      (rest : Runs p supplied name args (prior ++ [answer target actual edge response]) next u ok out n k) :
      Runs p supplied name args prior m h ok out n k
  | release (request : p.next name args prior = some (.request .release #[some value]))
      (rest : Runs p supplied name args (prior ++ [Exchange.release (some value)]) (Reference.release value m) h ok out n k) :
      Runs p supplied name args prior m h ok out n k
  | text (request : p.next name args prior = some (.request .textEq #[x,y])) (equal : equalText m x y = some bit)
      (rest : Runs p supplied name args (prior ++ [Exchange.textEq x y bit]) m h ok out n k) :
      Runs p supplied name args prior m h ok out n k

def Produces (p : Program) (supplied : Supply σ) : Supply σ := fun name args => Runs p supplied name args []

def replies (c : Contracts) (supplied : Supply σ) : Supply σ := fun name args m h ok out n k =>
  ∃ cells, supplied name args m h ok cells n k ∧ (c name).projection.project cells = out

end Vive.Compiler.Correspondence.Lexical.Owned.Exact
