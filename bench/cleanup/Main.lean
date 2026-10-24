import Colang.Cleanup

open Colang.Cleanup

def main : IO Unit := do
  IO.print <| (compile .auto (.branch .keep .finish)).emitC "cleanup_mixed"
  IO.print <| (compile .auto (.branch .keep .keep)).emitC "cleanup_live"
  IO.print <| (compile .mustFinish (.branch .finish .finish)).emitC "cleanup_dead"
