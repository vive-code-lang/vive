# Core source forms

Build the Core tools with `lake build` from `core/`. Run
`python3 tests/integration/source_forms/check.py` there for the additive exit
declaration checker/reference fixture. The focused runners below cover separate
source forms and native routes.

On a fallible Core instruction, a trailing standalone `?` continues on success and returns the procedure’s declared error state on refusal.

```vive
proc read_header in src:bytes value?:word ok = value err =
  bytes.read value src 0 u32be ?
  return ok
end
```

The elaborator uses the same ordinary failure edge and `return err` as a hand-written block. An owned local must be transferred or discharged before that edge. An argument listed on the error exit must still be live. Use an explicit failure label when a caller must clean up, retain a local for recovery, or choose another result. A native fault still takes the normal fault path. A successful final instruction still needs a valid successor.

Run `python3 tests/integration/source_forms/propagate.py` from `core/` with the pinned Core tools built. The fixture covers clean refusal, retained and consumed owners, invalid propagated exits and a callee fault.

## Word masks

`or dst a b` combines the bits of two unsigned 64-bit words. The reference executor, C emitter and Rust emitter consume the same checked operation. A word stays within 32 bits when both inputs do. Run `python3 tests/integration/source_forms/word_or.py` from `core/` to compare the reference and compiled results, including overlapping masks and bit 63.
