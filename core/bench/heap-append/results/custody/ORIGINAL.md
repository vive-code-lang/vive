The original combined tool invocation ran in /tmp/xatu-heap-append after the last capacity-selection edit. Its two children were:
taskset -c 56 env CC=/tmp/xatu-slot-run/clang-with-rt python3 core/bench/heap-append/check.py --sanitize >clang-room.log 2>&1
taskset -c 57 env CC=/usr/bin/gcc python3 core/bench/heap-append/check.py --sanitize >gcc-room.log 2>&1
Archive of bd985bc, rebuilt 330 targets on Linux x86-64, Clang 18.1.3 with separately located compiler-rt and GCC system 13. The two source files under core/bench/heap-append and binary_heap.vive match production 2906bc6. The original TemporaryDirectory harness removed compiled audit binaries and consumed per-case stdout in memory. Only original top-level outputs and Lake log survived. Any fully recorded replay is separate.

The separate replay exported `UBSAN_OPTIONS=halt_on_error=1` and `ASAN_OPTIONS=halt_on_error=1` before launching both compiler runs. Its original driver invocation is in `replay-launch.json`. The individual process records capture streams and status.
