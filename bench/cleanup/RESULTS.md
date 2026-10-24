# Scope cleanup on file descriptors

Compiled cleanup matched the C++ scope guards byte for byte across three functions on x86-64. The mixed case can finish a descriptor before calling an opaque function. If it retains the descriptor, cleanup takes place after the call and receives its exit reason. The other two variants always retain the descriptor or always finish it before the call. Prefix cancellation also cleans up the incoming descriptor. The always-finish variant uses abort for this case.

| October 24, 2026 | Mixed, bytes | Always retained, bytes | Always finished, bytes | Total object text, bytes |
| --- | ---: | ---: | ---: | ---: |
| Colang via C | 62 | 41 | 44 | 156 |
| C++ RAII | 62 | 41 | 44 | 156 |
| Rust ownership and Drop | 81 | 41 | 44 | 166 |

The named function sizes exclude alignment padding. Total text includes it. The Colang and C++ text sections and all nine callback relocation records matched. Clang chose two static call sites for the opaque function in the mixed case, including a tail call on the finished path. Each path that reaches work calls it once.

The initial emitter duplicated an interrupt check in both branches and emitted 89, 47 and 52 bytes. Hoisting the common check brought those sizes to 81, 41 and 44. Sending early interrupts and surviving owners to one cleanup block produced the sizes in the table. Lean proves that hoisting preserves prefix behavior. Its full lowering proof covers arbitrary finite branch trees, both resource policies, the ordering of work and terminal actions, and all three exit reasons. The C printer and native compilers are trust boundaries.

The shared C driver opens a fresh descriptor for each run. It checks descriptor liveness at the call, the exact terminal operation, the reason passed to cleanup, and closure on return. Each function ran all 27 combinations of two prefix choices and a work result. Some inputs exercise the same trace after an early exit. All 243 executions passed across the three implementations. The callback supplies the modeled failure or cancellation result. It does not interrupt a system call.

Run `python3 bench/cleanup/run.py` from the project with Lean 4.19.0 on PATH. It rebuilds the IR, emits C from the Lean implementation, and runs all native probes. The compiler versions were Clang 18.1.3 and rustc 1.95.0. All variants used optimization level 3 and baseline x86-64-v3 static code generation. C++ exceptions and RTTI were disabled, and Rust used panic abort. These measurements cover object code for cleanup with a shared C ABI. They exclude the linked runtime, the callbacks and I/O timing.
