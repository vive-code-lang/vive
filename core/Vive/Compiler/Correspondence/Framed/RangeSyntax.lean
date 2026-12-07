-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Framed.Phrases
import Vive.Compiler.Correspondence.Commands
import Vive.Surface.Frame.Logical.Traversal

/-! The binder, interval endpoints, view or table row are read from a
    single lexical header. Its traversal site keeps the parse witness. -/
namespace Vive.Compiler.Correspondence.Framed
open Surface (Expr Token Parse)

abbrev Predicate := Surface.Site × Phrase

def predicate? (header : Phrase) (endOfInputs : Nat) : Core.Result (Option Predicate) := do
  if endOfInputs == header.length then return none
  let key :: test := header.drop endOfInputs | throw "expected a traversal clause"
  unless key.val.text == "where" do throw "expected where before a traversal predicate"
  return some (key.val.toSite,test)

structure RangeSource where
  inputs : Surface.Frame.Logical.TraversalHead
  test : Option Predicate

def rangeHead (ctx : SyntaxContext) (header : Phrase) : Core.Result (Token × RangeSource) := do
  let (inputs,rest) ← Surface.Pass.finish (Surface.Frame.Logical.traversalHead ctx.logical) (header.cursor ctx)
  let test ← predicate? header rest.pos
  return (inputs.index,{inputs,test})

def SourceShape (ctx : SyntaxContext) (header : Phrase) (binder : Token) (source : RangeSource) : Prop :=
  ∃ rest, Surface.Pass.finish (Surface.Frame.Logical.traversalHead ctx.logical) (header.cursor ctx) = .ok (source.inputs,rest) ∧
    predicate? header rest.pos = .ok source.test ∧ binder = source.inputs.index

theorem rangeHead_written (run : rangeHead ctx header = .ok (binder, source)) :
    SourceShape ctx header binder source := by
  unfold rangeHead at run
  obtain ⟨⟨inputs,rest⟩,parsed,tail⟩ := Core.Result.bind_ok run
  obtain ⟨test,read,done_⟩ := Core.Result.bind_ok tail
  cases done_
  exact ⟨rest,parsed,read,rfl⟩

structure RangeSite where
  header : Phrase
  parser : SyntaxContext
  source : RangeSource
  count : Surface.Frame.CountLoop
  parses : rangeHead parser header = .ok (count.binder, source)

end Vive.Compiler.Correspondence.Framed

