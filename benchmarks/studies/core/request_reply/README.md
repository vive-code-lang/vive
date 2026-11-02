# Pthread request/reply product sizes

The original study gave the same two clients to public C82 and the compiler that introduced checked method effects. C82 gets the concrete policies in each client with the declaration qualifier removed. The second compiler accepts the open `nofault` declaration. Both generated procedures go into one uninstrumented executable alongside the original native pthread channel.

```sh
./benchmarks/bench study core-request-reply-products -- --cache /tmp/vive-reply
./benchmarks/bench study core-request-reply-products -- --unification --artifacts /tmp/vive-reply-products
```

The default builds `-O3` and `-Oz -flto` with function/data sections, dead-section removal and stripping. Each executable runs a successful request and the original refused request, and checks all six output words. The report records the two generated C files, each ELF section and whole-file size, whole-compiler footprint and byte equality. `--c82-native-c` and `--open-native-c` reuse the original built compilers. `--before-core` and `--core` reuse selected Core trees.

The historical compiler `eac1f67661fb9ced34029c3f19a70255557f5d72` and library `fc925124d3f4053b93698cbf3b13cfb5ca8783f5` were independent topic commits. The replay reconstructs their compiler and application sources with the two Git diffs in `history/` over public C82 `224169b907dbce076cf9795de34240feb191de7a`. [Public source base](https://github.com/vive-code-lang/vive/commit/224169b907dbce076cf9795de34240feb191de7a)

The selected before/after compilers receive the same concrete-policy form as C82. The open `method nofault` syntax belongs to the historical compiler trial. All four products execute identical procedure bodies, clients and pthread channel code.

`--explain-size` links all four combinations of the before/after paired and query units. It keeps the caller and channel fixed, checks both outcomes in each image, and saves the link maps and input text extents. `--check-only` runs the successful and refused real jobs on the `-O3` products.

The dispatch control restores the four lines that choose which joined call runs on the pthread. It recreates the complete before executable under both optimization settings. [Qualified source, sizes and outcomes](../../../results/2026-11-02-history/evidence/research/core-request-reply-products.md)
