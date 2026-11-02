# Transpose dispatch object sizes

`ffmpeg-transpose-dispatch-footprints` measures the original baseline, packed and row workers on Darwin arm64. For each worker it reads the physical Vive source, emitted C and Mach-O object lengths, then runs the Apple `size` tool to observe the text, data, ObjC, other sections and section total. `nm -gU` confirms the sole exported worker symbol. [Original source and object table](../../../../ports/ffmpeg/transpose/experiments/dispatch/README.md)

```sh
./benchmarks/bench study ffmpeg-transpose-dispatch-footprints
./benchmarks/bench study ffmpeg-transpose-dispatch-footprints -- --original-products /path/to/prepared
```

A cold run issues the three public Vive sources with Core `fc5d5d530` and compiles each with `cc -std=c11 -O3 -fPIC`. It accepts `--lake` for a Lean 4.19.0 installation and `--issuer` for an existing historical Core tree. A warm run opens and measures the objects. The original-products mode reads the nine surviving source, C and object files and checks all 24 original values. [Original provenance](../../../../ports/ffmpeg/transpose/experiments/dispatch/macos-arm64/provenance.json)

Both the original-product readback and a fresh 231-target issuer build reproduced all 24 sizes on the M5. The fresh and original Vive/C files were byte-identical. Apple Clang 21.0.0 build 2100.4.1.1 produced the same disassembled worker text as the original build 2100.3.34.2. The Mach-O file bytes differed, and the qualification preserves both sets of build metadata. The warm command took 0.239 seconds. [M5 qualification](footprints-m5.json) · [Separate registered graph clocks](README.md)
