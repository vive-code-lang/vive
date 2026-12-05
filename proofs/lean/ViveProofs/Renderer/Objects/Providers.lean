-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.CSignatures
import ViveProofs.Packages.Symbol.Label

/-! A provider guard distinguishes each generated C declaration by
    symbol, parameter roles and exact nested callback contracts. -/
namespace ViveProofs.Renderer.Objects.Providers
open Vive.Core Native
open Packages.Symbol.Encoding (typeLabel_inj)

private theorem suffix {a x y : String} (h : a ++ x = a ++ y) : x = y := by
  have eq : a.toList ++ x.toList = a.toList ++ y.toList := congrArg String.toList h
  exact congrArg String.mk (List.append_cancel_left eq)

private theorem mapped {xs ys : List α} {f : α → String} (id_ : ∀ {a b}, f a = f b → a = b)
    (eq : xs.map f = ys.map f) : xs = ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all
  | cons x xs ih =>
    cases ys with
    | nil => cases eq
    | cons y ys =>
      obtain ⟨item,more⟩ := List.cons.inj eq
      rw [id_ item,ih more]

private theorem slot {x y} (h : slotWord x = slotWord y) : x = y := by
  obtain ⟨t,a⟩ := x
  obtain ⟨u,b⟩ := y
  have first := congrArg (fun s : String => s.toList.head?) h
  have rest := congrArg (fun s : String => String.mk s.toList.tail) h
  cases a <;> cases b <;> cases first <;> exact Prod.ext (typeLabel_inj rest) rfl

theorem callback (h : callbackKey xs = callbackKey ys) : xs = ys :=
  mapped slot (Wire.Component.sequence.mp h)

private theorem param (eq : parameterWord x = parameterWord y) : x = y := by
  have first := congrArg (fun s : String => s.toList.head?) eq
  have rest := congrArg (fun s : String => String.mk s.toList.tail) eq
  cases x <;> cases y <;> cases first <;> try rfl
  all_goals congr 1
  all_goals first
    | exact typeLabel_inj rest
    | exact callback rest
    | exact Wire.Component.sequence.mp rest

private theorem source (x y : Provider) (eq : x.words = y.words) : x = y := by
  cases x <;> cases y <;> simp [Provider.words] at eq <;> try rfl
  · rw [mapped param eq]
  · rename_i n m
    have same := congrArg String.toNat? eq
    rw [(Wire.Numeral.rendered n).parse, (Wire.Numeral.rendered m).parse] at same
    rw [Option.some.inj same]

theorem prototype : providerKey a x = providerKey b y ↔ a = b ∧ x = y := by
  constructor
  · intro h
    obtain ⟨sym,body⟩ := List.cons.inj (Wire.Component.sequence.mp (suffix h))
    exact ⟨sym,source _ _ body⟩
  · rintro ⟨rfl,rfl⟩; rfl

private theorem methodSlot {x y} (h : methodWord x = methodWord y) : x = y := by
  obtain ⟨t,a⟩ := x
  obtain ⟨u,b⟩ := y
  have first := congrArg (fun s : String => s.toList.head?) h
  have rest := congrArg (fun s : String => String.mk s.toList.tail) h
  cases a <;> cases b <;> cases first <;> exact Prod.ext (typeLabel_inj rest) rfl

private theorem methods {xs ys : List (String × MethodSlots)}
    (eq : xs.flatMap (fun (name,slots) => [name,methodKey slots]) =
      ys.flatMap (fun (name,slots) => [name,methodKey slots])) : xs = ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all
  | cons x xs ih =>
    cases ys with
    | nil => cases eq
    | cons y ys =>
      obtain ⟨a,b⟩ := x
      obtain ⟨c,d⟩ := y
      obtain ⟨name,tail⟩ := List.cons.inj eq
      obtain ⟨key,tail⟩ := List.cons.inj tail
      rw [name,mapped methodSlot (Wire.Component.sequence.mp key),ih tail]

theorem interface : interfaceKey a xs = interfaceKey b ys ↔ a = b ∧ xs = ys := by
  constructor
  · intro eq
    obtain ⟨name,items⟩ := List.cons.inj (Wire.Component.sequence.mp (suffix eq))
    exact ⟨name,methods items⟩
  · rintro ⟨rfl,rfl⟩; rfl

theorem record : recordGuard a xs = recordGuard b ys ↔ a = b ∧ xs = ys := by
  constructor
  · exact fun eq => List.cons.inj (Wire.Component.sequence.mp (suffix eq))
  · rintro ⟨rfl,rfl⟩; rfl

end ViveProofs.Renderer.Objects.Providers
