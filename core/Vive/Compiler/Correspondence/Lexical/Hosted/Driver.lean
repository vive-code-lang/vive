-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.Hosted.Executable
import Vive.Core.Reference.Provider.ReplayComplete

/-! Address the Reference driver and the lexical interpreter by the
    same declared symbol. Replaying a functional provider recovers
    every finite relational outcome. -/
namespace Vive.Compiler.Correspondence.Lexical
open Core Core.Reference Region.Reference
namespace HostFrame

def driver (call : ProviderFn σ) : Provider.Driver σ := fun proc args m state =>
  match proc.nativeLeaf with
  | some (.external n) => (call n args m state).elim (.error s!"no response from '{n}'") .ok
  | _ => .error "expected a named native leaf"

theorem driver_coherent (call : ProviderFn σ) : (driver call).coherent := by
  intro p q key first second
  funext args m state
  simp [driver,first,second]

private theorem supplied {leaf : NativeLeaf} {q : Proc} {call : ProviderFn σ} (native : q.nativeLeaf = some leaf) :
    driver call q args m a = .ok (out,b) ↔ oracle call leaf args m a out b := by
  simp only [driver,native,oracle]
  cases leaf <;> try simp
  rename_i name
  cases call name args m a <;> simp

theorem driver_oracle (call : ProviderFn σ) : (driver call).oracle = oracle call := by
  funext leaf args m a out b
  apply propext
  constructor
  · rintro ⟨q,native,r⟩
    exact (supplied native).mp r
  · intro h
    let proc := {(default : Proc) with nativeLeaf := some leaf}
    exact ⟨proc,rfl,(supplied rfl).mpr h⟩

theorem run_iff (call : ProviderFn σ) :
    Provider.Execution p policy (oracle call) f ks m state result mem last ↔
      ∃ k, ((driver call).run p policy k f ks m state).map Subtype.val = .ok (result,mem,last) := by
  rw [←driver_oracle]
  exact Provider.Driver.run_iff _ (driver_coherent call)

end HostFrame

end Vive.Compiler.Correspondence.Lexical
