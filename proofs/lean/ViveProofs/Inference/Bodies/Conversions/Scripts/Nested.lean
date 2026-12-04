-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Bodies.Conversions.Scripts.Region
import ViveProofs.Inference.Bodies.Conversions.Scripts.Combine

/-! A nested scope restores its parent and shares the
    types of outer bindings. Both a scope and a loop
    preserve the paired trace of a nested block. -/
namespace ViveProofs.Inference.Bodies.Conversions.Scripts
open Vive.Surface Vive.Surface.Elaboration Unification

open Bodies.Blocks (Config config action observe output)


open Blocks (Layer enterScope enterLoop)

def inScope (rule : Policy World (α × World)) : Policy World α :=
  fun w out ds => ∃ z, rule (enterScope w) ((out.1,z),out.2) ds

private theorem lexical {rule : Policy World (α × World)}
    (same : ∀ w v z hs ds, rule w ((v,z),hs) ds → z.depth = w.depth) :
    wrapped .lexical rule = retains (inScope rule) := by
  funext w ⟨⟨v,z⟩,hs⟩ ds
  have eq (a) (h : rule (enterScope w) ((v,a),hs) ds) : Layer.leave .lexical w a = w := by
    have depth : a.depth = w.depth := same (enterScope w) _ _ _ _ h
    simp [Layer.leave,depth]
  apply propext
  constructor
  · rintro ⟨a,h,e⟩; exact ⟨⟨a,h⟩,e.trans (eq a h)⟩
  · rintro ⟨⟨a,h⟩,e⟩; exact ⟨a,h,e.trans (eq a h).symm⟩

theorem iteration (ctx : Input lang q)
    (h : Tracks (Layer.iteration.push q) (world (Layer.iteration.push q)) (retains rule) act) :
    Tracks q (world q) (retains (fun w => rule (enterLoop w))) (Layer.iteration.region act) := by
  apply (encases .iteration ctx h).congr
  intro σ ⟨⟨v,z⟩,hs⟩ ds
  simp [wrapped,frame,Layer.enter,Layer.leave,enterLoop,retains,and_assoc,exists_and_left]

def Checked (lang : Heads) (env : TypeEnv) (xs : Array Stmt) :=
  ∀ q, Entry lang q → q.env = env → Tracks q (world q) (block lang.target (config q) xs.toList) (statements xs)

abbrev arm (dest : Targets) (c : Config) (xs : Array Stmt) := inScope (block dest c xs.toList)

theorem Checked.nested (s : Checked lang env xs) (ctx : Entry lang q) (cfg : q.env = env) :
    Tracks q (world q) (retains (arm lang.target (config q) xs)) (Elaboration.nested (statements xs)) := by
  have held := encases .lexical ctx.context (s _ (ctx.push .lexical) cfg)
  rw [lexical (fun _ _ _ _ _ h => Block.depth h)] at held
  exact held

end ViveProofs.Inference.Bodies.Conversions.Scripts
