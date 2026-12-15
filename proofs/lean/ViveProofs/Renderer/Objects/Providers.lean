-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.CSignatures
import ViveProofs.Packages.Symbol.Label

/-! A provider guard distinguishes each generated C declaration by
    symbol, parameter roles and exact nested callback contracts. -/
namespace ViveProofs.Renderer.Objects.Providers
open Vive.Core Native
open Packages.Symbol.Encoding (typeLabel_inj)

private theorem methodSlot {x y} (h : methodWord x = methodWord y) : x = y := by
  obtain ⟨t,a⟩ := x
  obtain ⟨u,b⟩ := y
  have first := congrArg (fun s : String => s.toList.head?) h
  have rest := congrArg (fun s : String => String.mk s.toList.tail) h
  cases a <;> cases b <;> cases first <;> exact Prod.ext (typeLabel_inj rest) rfl

theorem callback (h : methodKey xs = methodKey ys) : xs = ys :=
  (List.map_inj_right @methodSlot).mp (Wire.Component.sequence.mp (by
    simpa only [Vive.Identifier.sequence,List.foldl_map,methodKey] using h))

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
  · rw [(List.map_inj_right @param).mp eq]
  all_goals
    rename_i n m
    have same := congrArg String.toNat? eq
    rw [(Wire.Numeral.rendered n).parse, (Wire.Numeral.rendered m).parse] at same
    rw [Option.some.inj same]

theorem prototype : providerKey a x = providerKey b y ↔ a = b ∧ x = y := by
  constructor
  · intro h
    have eq : a :: x.words = b :: y.words := (Wire.Component.prefixed "VV_PROVIDER_").mp h
    obtain ⟨sym,body⟩ := List.cons.inj eq
    exact ⟨sym,source _ _ body⟩
  · rintro ⟨rfl,rfl⟩; rfl

private theorem methods {xs ys : List (String × MethodSlots)}
    (eq : xs.flatMap (fun (name,slots) => [name,methodKey slots]) =
      ys.flatMap (fun (name,slots) => [name,methodKey slots])) : xs = ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all
  | cons x xs ih =>
    cases ys with
    | nil => cases eq
    | cons y ys =>
      obtain ⟨name,tail⟩ := List.cons.inj eq
      obtain ⟨key,tail⟩ := List.cons.inj tail
      rw [show x = y from Prod.ext name (callback key),ih tail]

theorem interface : interfaceKey a xs = interfaceKey b ys ↔ a = b ∧ xs = ys := by
  constructor
  · intro eq
    have key (name : String) (ms : List (String × MethodSlots)) :
        interfaceKey name ms =
          (name :: ms.flatMap fun (n,ss) => [n,methodKey ss]).foldl Vive.Identifier.appendComponent "VV_INTERFACE_" := by
      simp only [interfaceKey,List.foldl_cons]
      generalize Vive.Identifier.appendComponent _ name = out
      induction ms generalizing out <;> simp_all
    rw [key,key] at eq
    obtain ⟨name,items⟩ := List.cons.inj ((Wire.Component.prefixed _).mp eq)
    exact ⟨name,methods items⟩
  · rintro ⟨rfl,rfl⟩; rfl

theorem record : recordGuard a xs = recordGuard b ys ↔ a = b ∧ xs = ys := by
  simpa only [List.cons.injEq] using
    (Wire.Component.prefixed (xs := a :: xs) (ys := b :: ys) "VV_DEFINED_")

end ViveProofs.Renderer.Objects.Providers
