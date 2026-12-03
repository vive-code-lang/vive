-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Packages.Promises.Rules

/-! Public ABI facts, their directions of change and encoded fields. -/
namespace ViveProofs.Packages.Contracts
open Lean Vive.Core Vive.Compiler.Package
open Wire.Object (rows)

theorem array [ToJson α] (xs : List α) : toJson xs = Json.arr (xs.map toJson).toArray := by
  change Json.arr (xs.toArray.map toJson) = _
  simp

theorem decoded {α} [ToJson α] (inj : ∀ x y : α, Promises.item (toJson x) = Promises.item (toJson y) → x = y)
    (xs ys : List α) : Subset (toJson xs) (toJson ys) ↔ xs ⊆ ys := by
  rw [array,array,arrays]
  simp only [items,List.toList_toArray,List.map_map]
  constructor
  · intro sub x hit
    obtain ⟨y,m,same⟩ := List.mem_map.mp (sub (List.mem_map.mpr ⟨x,hit,rfl⟩))
    exact (inj y x same) ▸ m
  · intro sub y m
    obtain ⟨x,hit,rfl⟩ := List.mem_map.mp m
    exact List.mem_map.mpr ⟨x,sub hit,rfl⟩

theorem labels (xs ys : List String) : Subset (toJson xs) (toJson ys) ↔ xs ⊆ ys := by
  apply decoded
  intro x y h
  change Promises.Item.label x = Promises.Item.label y at h
  exact Promises.Item.label.inj h

theorem places (xs ys : List Nat) : Subset (toJson xs) (toJson ys) ↔ xs ⊆ ys := by
  apply decoded
  intro x y h
  have eq : toString (Int.ofNat x) = toString (Int.ofNat y) := Promises.Item.number.inj h
  have same := congrArg String.toInt? eq
  simpa only [Wire.parse_rendered,Option.some.injEq,Int.ofNat.injEq] using same

def fixed (m : Member) (shape : Option Json) : Wire.Object.Fields := [
  ("frame",Promises.frame (clientSignature m.signature) shape),("requires",Promises.unique (Promises.needs m)),
  ("ensures",toJson (Promises.guarantees m)),("readOnly",toJson m.abi.readOnly),
  ("bankWrites",toJson m.abi.byteBankWrites),("trust",toJson m.abi.grants)]

def description (m : Member) (shape : Option Json) := fixed m shape ++ (Promises.effects m).toList.map ("effects",·)

theorem encoded (m : Member) (shape : Option Json) : Promises.offer m shape = Json.mkObj (description m shape) := by
  unfold Promises.offer description
  cases Promises.effects m with
  | none => rfl
  | some fields => exact (Wire.Object.last (fixed m shape) "effects" fields).symm

theorem distinct (m : Member) (shape : Option Json) : ((description m shape).map Prod.fst).Nodup := by
  unfold description fixed
  cases Promises.effects m <;> simp

variable {m : Member} {shape : Option Json} {key : String} {v promise : Json}

theorem valid : Wire.Object.Valid (Promises.offer m shape) := by rw [encoded]; apply Wire.Object.valid

theorem offered : (Promises.offer m shape).getObjVal? key = .ok v ↔ (key,v) ∈ description m shape := by
  rw [encoded,Wire.Object.field (distinct _ _)]

theorem carried (conforms : Entry promise (Promises.offer m shape)) (asked : (key,prior) ∈ rows promise)
    (actual : (key,v) ∈ description m shape) : Preserves key prior v := by
  obtain ⟨_,found,ok⟩ := conforms.2 key prior asked
  cases Except.ok.inj (found.symm.trans (offered.mpr actual))
  exact ok

theorem trust (h : Entry promise (Promises.offer m shape)) (asked : ("trust",toJson (prior : List String)) ∈ rows promise) :
    m.abi.grants ⊆ prior := (labels _ _).mp (carried h asked (by simp [description,fixed]))

theorem readOnly (h : Entry promise (Promises.offer m shape)) (asked : ("readOnly",toJson (prior : List Nat)) ∈ rows promise) :
    prior ⊆ m.abi.readOnly := (places _ _).mp (carried h asked (by simp [description,fixed]))

theorem bankWrites (h : Entry promise (Promises.offer m shape)) (asked : ("bankWrites",toJson (prior : List Nat)) ∈ rows promise) :
    m.abi.byteBankWrites ⊆ prior := (places _ _).mp (carried h asked (by simp [description,fixed]))

theorem ensures (h : Entry promise (Promises.offer m shape)) (asked : ("ensures",toJson (prior : List String)) ∈ rows promise) :
    prior ⊆ Promises.guarantees m := (labels _ _).mp (carried h asked (by simp [description,fixed]))

theorem guarantees (m : Member) (n : String) : n ∈ Promises.guarantees m ↔
    (n = "withoutRefusal" ∧ m.withoutRefusal) ∨ (n = "faultFree" ∧ m.mayFault = false) ∨
    (n = "workerSafe" ∧ m.workerSafe) ∨ (n = "isolated" ∧ m.abi.isolated) ∨
    (n = "deadlockFree" ∧ m.signature.deadlockFree) := by
  have mem (props : List (String × Bool)) : n ∈ (props.filter Prod.snd).map Prod.fst ↔ (n,true) ∈ props := by
    simp [List.mem_map]
  rw [Promises.guarantees,mem]
  simp

def supplied (s : Vive.Surface.Package.SourceScheme) : Wire.Object.Fields := [
  ("frame",Vive.Surface.SyntaxJson.numericScheme s.unit.declarations[0]!),("numeric",toJson s.requirements),
  ("effects",.arr #[])]

theorem scheme (s : Vive.Surface.Package.SourceScheme) : Promises.schemeOffer s = Json.mkObj (supplied s) := rfl

theorem scheme_key : (Promises.schemeOffer s).getObjVal? k = .ok v ↔ (k,v) ∈ supplied s := by
  rw [scheme,Wire.Object.field (by simp [supplied])]

theorem numeric {prior : Vive.Surface.NumericRequirements}
    (h : Entry promise (Promises.schemeOffer s)) (asked : ("numeric",toJson prior) ∈ rows promise) :
    prior.implies s.requirements := by
  obtain ⟨_,hit,accepts⟩ := h.2 _ _ asked
  simp [scheme_key,supplied] at hit
  subst_vars
  change Domain (toJson prior) (toJson s.requirements) at accepts
  simpa [Domain,numeric_roundtrip] using accepts

theorem widening (h : Entry (Promises.schemeOffer before) (Promises.schemeOffer after)) :
    Widens before.requirements after.requirements := by
  apply widens (numeric h ?_)
  rw [scheme,Wire.Object.pairs (by simp [supplied])]
  simp [supplied]

end ViveProofs.Packages.Contracts
