-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Bodies.Group.Joint
import ViveProofs.Inference.Persistence.Across

/-! A successful procedure check witnessed its own entry
    contract. The rest of the group can therefore be
    interpreted without assuming those contracts beforehand. -/
namespace ViveProofs.Inference.Bodies.Checking
open Vive.Surface Vive.Surface.Elaboration Unification

open ViveProofs.Effects.Generation (Sequence)

structure Shape (allowed : Token → Prop) (q : Problem) (w : Work) : Prop where
  names : ∃ sig, q.signatures[w.decl.name.text]? = some sig ∧ Group.labels sig.params.toList = Group.names w
  body : ∃ xs, w.function.body = .statements xs ∧ Blocks.Forms allowed q.env xs

theorem Shape.after (h : Shape allowed q w) (next : Persistence.Progress q z) : Shape allowed z w := by
  obtain ⟨names,body⟩ := h
  exact ⟨by rw [next.signatures]; exact names,by rw [next.env]; exact body⟩

theorem Shape.supported (h : Shape allowed q w) (ok : Parser.Reads (infer w) q row z) : Group.Supported allowed q w := by
  obtain ⟨f,found,names⟩ := h.names
  obtain ⟨_,t,entry,_⟩ := Persistence.infer_entry ok
  have sig : Persistence.signature q w = f := by
    simp [Persistence.signature,Std.HashMap.get!_eq_getElem!,Std.HashMap.getElem!_eq_getD_default,
      Std.HashMap.getD_eq_getD_getElem?,found]
  exact ⟨⟨f,t,found,names,sig ▸ entry⟩,h.body⟩

def Shapes (allowed : Token → Prop) (q : Problem) (xs : List Work) := ∀ w ∈ xs, Shape allowed q w

theorem Shapes.next (h : Shapes allowed q (w::ws)) (read : Parser.Reads (infer w) q row z) : Shapes allowed z ws :=
  fun a m => (h a (.tail _ m)).after ((Persistence.infer_keeps w).success read)

theorem grow (h : Group.Header q w f t) (k : Persistence.Progress q z) : Group.Header z w f t :=
  ⟨by rw [k.signatures]; exact h.lookup,h.names,h.entry.grow k.env k.store⟩

def HeadersAt (q : Problem) (ws : List Work) := ∀ w ∈ ws, ∃ f t, Group.Header q w f t

theorem HeadersAt.grow (h : HeadersAt q ws) (k : Persistence.Progress q z) : HeadersAt z ws := by
  intro w m
  obtain ⟨f,t,ok⟩ := h w m
  exact ⟨f,t,Checking.grow ok k⟩

structure Collected (allowed : Token → Prop) (q z : Problem) (ws : List Work) : Prop where
  active : Group.Enabled allowed q ws
  entries : HeadersAt z ws
  progress : Persistence.Progress q z

theorem collect (runs : Sequence infer ws q rows z) (shapes : Shapes allowed q ws) : Collected allowed q z ws := by
  induction runs with
  | nil => exact ⟨trivial,by simp [HeadersAt],.refl _⟩
  | cons run rest ih =>
    have head := (shapes _ (.head _)).supported run
    have more := ih (shapes.next run)
    have all := ((Persistence.infer_keeps _).success run).then more.progress
    refine ⟨⟨head,?_⟩,?_,all⟩
    · intro r u cs second _
      cases (EStateM.Result.ok.inj (second.symm.trans run)).2
      exact more.active
    · intro a mem
      rcases List.mem_cons.mp mem with rfl|hit
      · obtain ⟨f,t,h⟩ := head.header
        exact ⟨f,t,grow h all⟩
      · exact more.entries a hit

theorem generated {work : Array Work} (ready : Group.ReadyGroup allowed q) (shape : Shapes allowed q work.toList)
    (ok : work.mapM infer q = .ok rows z) :
    (∃ cs, Generated (ignored _) q (world q) (Group.language q work.toList) rows z cs .group) ∧ HeadersAt z work.toList := by
  have collected := collect (Sequence.array ok) shape
  have made := Group.generates_enabled ready collected.active
  rw [ok] at made
  exact ⟨made,collected.entries⟩

end ViveProofs.Inference.Bodies.Checking
