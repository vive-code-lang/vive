-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Views.Worker.Labels
import Vive.C.Statement

/-! A copied C block retains its own physical label. This map proposes
    the corresponding source PC for validation. Calls retain their
    physical continuation labels in the suspended C frame. -/
namespace Vive.C.Views.Control

def name (l : String) : String :=
  if !l.contains '_' then l else
    match l.splitOn "_" with
    | [head,"@seed","motion","init"] | [head,"@move"] | [head,"@compare"] | [head,"@fallback"] | [head,"entry"] => head
    | [head,"motion","init"] => "L" ++ toString (((head.drop 1).toNat?).getD 0 + 1)
    | [head,"motion","advance"] => head
    | [_,"motion","first",pc] | [_,"motion","lap",pc] | [_,"tile",pc] | [_,"ordered",_,pc] => "L" ++ pc
    | [head,"bounded",_] | [head,"lap",_] => head
    | _ => l

def byte (t : Transfer) := {t with success := name t.success, failure := t.failure.map name}
def packed (t : Packed) := {t with success := name t.success, refusal := t.refusal.map (fun p : Scalar.Expr × String => (p.1,name p.2))}
def gate (t : Ordered) := {t with yes := name t.yes, no := name t.no}

def target : Block → Block
  | .jump l => .jump (name l)
  | .window w y n => .window w (name y) (name n)
  | .borrow p q l => .borrow p q (name l)
  | .assign p e l => .assign p e (name l)
  | .equal p x y l => .equal p x y (name l)
  | .branch c y n => .branch c (name y) (name n)
  | .byte cond t => .byte cond (byte t)
  | .packed t => .packed (packed t)
  | .gate t => .gate (gate t)
  | .seeking p => .seeking p
  | .spanCopy p => .spanCopy p
  | .prefixScan p => .prefixScan p
  | .lanes p => .lanes p
  | .scan p => .scan p
  | .copying p => .copying p
  | .mapping p => .mapping p
  | .affine p => .affine p
  | .rectangle p => .rectangle p
  | .fill p => .fill p
  | .mark t => .mark t
  | .opening o => .opening o
  | .increment i => .increment i
  | .preheader p => .preheader p
  | .capacity c => .capacity c
  | .memmove p => .memmove p
  | .relocate p => .relocate p
  | .bounded b => .bounded b
  | .tiled s => .tiled s
  | .counted t => .counted t
  | .calculation p => .calculation p
  | .product p => .product p
  | .call site => .call site
  | .ret k => .ret k

structure Attached (w : Worker) (loc : String) (pc : Nat) : Prop where
  marked : name loc = C.label pc
  present : (w.fetch loc).isSome

instance : Decidable (Attached w loc pc) :=
  decidable_of_iff (name loc = C.label pc ∧ (w.fetch loc).isSome)
    ⟨fun h => ⟨h.1,h.2⟩,fun h => ⟨h.marked,h.present⟩⟩

def copies (w : Worker) := w.blocks.filterMap fun (l,_) =>
  let base := name l
  if base == l then none else some (base,l)

def labels (cs : List (String × String)) (pc : Nat) :=
  cs.filterMap fun (base,l) => if base == C.label pc then some l else none

theorem Attached.labels (ok : Attached w loc pc) : loc = C.label pc ∨ loc ∈ labels (copies w) pc := by
  by_cases direct : loc = C.label pc
  · exact .inl direct
  right
  obtain ⟨b,hit⟩ := Option.isSome_iff_exists.mp ok.present
  obtain ⟨_,_,eq,_⟩ := List.lookup_eq_some_iff.mp hit
  have mem : (loc,b) ∈ w.blocks := by rw [eq]; simp
  have shadow : (C.label pc,loc) ∈ copies w := List.mem_filterMap.mpr ⟨_,mem,by simp [ok.marked,Ne.symm direct]⟩
  exact List.mem_filterMap.mpr ⟨_,shadow,by simp⟩
end Vive.C.Views.Control
