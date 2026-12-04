-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Exchange.Bindings

/-! From the selected operands and the checked statement, derive the
paired effect at any represented frame. The logical changes are read
from the actual resulting Core slots. -/
namespace ViveProofs.Renderer.Exchange
open Vive Core Core.Reference Compiler.Optimization.Exchange
open C.Exchange (WordStore Presence Ports Reads Key Heap Backed)
variable {e : Native.Emitter}

private theorem replacement {xs : Array Value} (cap : Option Nat)
    (legal : locations ⟨k,.exchange a o⟩ slots) (index : readArg slots a = .ok (operand slots a))
    (owner : liveAt slots k = .ok (root cap xs)) (item : liveAt slots o = .ok v)
    (cert : C.Exchange.Match ts ⟨base,ty,.exchange i u bound⟩ b yes no)
    (extent : Reads s (C.Exchange.extent base bound) n) (size : n.toNat = xs.size)
    (pos : Reads s i (operand slots a))
    (initial : Backed ⟨base,[],u⟩ cert.words.paths project h (visible ⟨k,.exchange a o⟩ slots)) :
    Refines policy ⟨k,.exchange a o⟩ slots mem ⟨base,[],u⟩ cert.words.paths project yes no (b.run s live_ h) h := by
  have use_ := offered (q := ⟨k,.exchange a o⟩) owner rfl item
  rw [use_,patch] at initial
  apply refines legal (by simp [Move.other]) (runExchange owner index item)
  have agrees := cert.exchange (live := live_) extent size pos initial
  simpa [exchanged,patch,targets] using agrees

theorem statement (q : Request) (p : Plan) (select : Selection e pc q p)
    (cert : C.Exchange.Match ts p.expected b yes no)
    (sep : q.move.other ≠ some q.store) (input : Inputs q e p slots s live_)
    (initial : Backed (ports p.expected) cert.words.paths project h (visible q slots)) :
    Refines policy q slots mem (ports p.expected) cert.words.paths project yes no (b.run s live_ h) h := by
  have valid := input.locations sep
  obtain ⟨k,move⟩ := q
  obtain ⟨store,elem,base,ty,act⟩ := p
  obtain ⟨_,_,_,ways⟩ := select
  obtain ⟨storage,item,ix,words,extra⟩ := input
  cases ways with
  | @swap a i b j span l r _ =>
    obtain ⟨cap,xs,n,owner,len_,size⟩ := storage
    rw [noItem (q := ⟨k,.swap a b⟩) owner rfl] at initial
    have x := ix a (by simp [arguments])
    have y := ix b (by simp [arguments])
    apply refines valid (by simp [updated]) (runSwap owner x y)
    exact cert.swap len_ size (words _ (by simp [arguments]) _ l) (words _ (by simp [arguments]) _ r) extra initial
  | @reverse a i b j l r =>
    obtain ⟨cap,xs,n,owner,len_,size⟩ := storage
    rw [noItem (q := ⟨k,.reverse a b⟩) owner rfl] at initial
    have x := ix a (by simp [arguments])
    have y := ix b (by simp [arguments])
    apply refines valid (by simp [updated]) (runReverse owner x y)
    exact cert.reverse len_ size (words _ (by simp [arguments]) _ l) (words _ (by simp [arguments]) _ r) initial
  | @vector a i o u l _ =>
    obtain ⟨cap,xs,n,owner,len_,size⟩ := storage
    obtain ⟨v,hold⟩ := item o rfl
    exact replacement (some cap) valid (ix a (by simp [arguments])) owner hold cert len_ size
      (words _ (by simp [arguments]) _ l) initial
  | @fixed a i o u n l _ =>
    obtain ⟨xs,owner,size,bound⟩ := storage
    obtain ⟨v,hold⟩ := item o rfl
    apply replacement none valid (ix a (by simp [arguments])) owner hold cert (C.Exchange.fixed s base bound)
      ((UInt64.toNat_ofNat_of_lt' bound).trans size) (words _ (by simp [arguments]) _ l) initial
  | @member a i o u f l _ =>
    obtain ⟨n,rows,owner,marks,fits⟩ := storage
    obtain ⟨v,hold⟩ := item o rfl
    rw [offered (q := ⟨k,.member a f o⟩) owner rfl hold] at initial
    apply refines valid (by simp [Move.other]) (runMember owner (ix a (by simp [arguments])) hold)
    exact cert.field (words _ (by simp [arguments]) _ l) marks fits initial

end ViveProofs.Renderer.Exchange
