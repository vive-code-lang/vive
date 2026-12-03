-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Collection.Model

/-! Decode named input leaves into an assignment. A combined
    assignment satisfies every leaf when the names are independent. -/
namespace Vive.Core.Reference.Library.Collection

namespace Decode
inductive Key where
  | word (name : String)
  | object (name : String)
  | store (src : Source)
  deriving DecidableEq
abbrev Data : Key → Type | .word _ => UInt64 | .object _ => Value | .store s => Store s.kind
def get (r : Input) : (k : Key) → Data k
  | .word n => r.scalar n | .object n => r.object n | .store s => r.store s
abbrev Binding := Sigma Data
private def lookup (init : Input) (key : Key) : List Binding → Data key
  | [] => get init key
  | b::bs => if eq : b.fst=key then eq ▸ b.snd else lookup init key bs
def fresh (args : List Binding) := (args.map Sigma.fst).Nodup
instance (args : List Binding) : Decidable (fresh args) := inferInstanceAs (Decidable (List.Nodup _))
private theorem found (b : Binding) (h : b∈bs) (distinct : fresh bs) : lookup init b.fst bs = b.snd := by
  induction bs with
  | nil => contradiction
  | cons head tail ih =>
    rcases List.mem_cons.mp h with rfl | rest
    · simp [lookup]
    · have hs := List.nodup_cons.mp distinct
      have ne : head.fst≠b.fst := by
        intro eq; exact hs.1 (List.mem_map.mpr ⟨b,rest,eq.symm⟩)
      simpa [lookup,ne] using ih rest hs.2

def assign (init : Input) (args : List Binding) : Input :=
  { init with
    scalar := fun n => lookup init (.word n) args
    object := fun n => lookup init (.object n) args
    store := fun s => lookup init (.store s) args }
def Fits (r : Input) (args : List Binding) := ∀ a∈args,get r a.fst=a.snd

theorem fits (distinct : fresh args) : Fits (assign init args) args := by
  intro a h
  have same (k : Key) : get (assign init args) k = lookup init k args := by cases k <;> rfl
  rw [same]; exact found a h distinct

structure Evidence (P : Input → Prop) where
  bindings : List Binding
  proof : ∀ r, Fits r bindings → P r
namespace Evidence
def pure (h : ∀ r, P r) : Evidence P := ⟨[],fun r _ => h r⟩
def one (k : Key) (v : Data k) : Evidence (fun r => get r k=v) :=
  ⟨[⟨k,v⟩],fun _ h => h ⟨k,v⟩ (by simp)⟩
def map (s : Evidence P) (fn : ∀ r, P r → Q r) : Evidence Q :=
  ⟨s.bindings,fun r h => fn r (s.proof r h)⟩
def both (s : Evidence P) (t : Evidence Q) (fn : ∀ r, P r → Q r → U r) : Evidence U :=
  ⟨s.bindings++t.bindings,fun r h =>
    fn r (s.proof r (fun a p => h a (List.mem_append_left _ p))) (t.proof r (fun a q => h a (List.mem_append_right _ q)))⟩
end Evidence
end Decode

end Vive.Core.Reference.Library.Collection
