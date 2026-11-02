# Native size of static policy dispatch

`./benchmarks/bench study core-static-policy-size` builds the original eight-policy input. `--profile original` restores 1, 8 and 32 nominal fallback types. The public dispatch takes a runtime tag and one 64-bit word. Tag zero selects a specialization that refuses zero. Each nominal fallback computes the same wrapping expression and adds its tag. Unknown tags refuse and leave the output untouched.

The original producer compares a generic forwarding procedure with explicitly shared calls under Clang 18 at `-O3/-Oz` and GCC at `-O3/-Os`. The control producer issues equivalent C++ templates under Clang++ and G++, and a Rust trait at speed and size optimization. A third producer changes the C++ tag switch to an explicit branch chain and compares its relocatable text with the corresponding GCC Vive object. [Vive producer](producer/size_study.py) · [C++ and Rust controls](producer/control_sizes.py) · [G++ branch chain](producer/chain_sizes.py)

The receiver measures generated C length, relocatable text, the sum of text, read-only data, data and BSS, object file length and complete stripped shared-library length. It separately compares the linked text and stripped images of the two Vive source forms, the stripped Clang++ images and the G++ branch-chain object text. All original C-ABI outputs, refusal sentinels and checked reference results run before reporting. [Original Vive rows](original/measurements.tsv) · [Original controls](original/external.tsv) · [Original chain rows](original/chain.tsv)

The historical issuer is `8cb65a78`. The matched comparison issues the same programs at `b5df8260c` and `c6014b6e7`, omitting the retired storage import for the unified frontend. Supply `--historical-core`, `--before-core` and `--after-core` to reuse these SDKs. Use `--products DIR` to retain fresh artifacts, or `--archived-products DIR` to compare with the original `policy-size` product directory. [Receiver](replay.py)

On the Xeon 8573C, the historical compiler reproduced all 48 table rows and all 96 retained products byte for byte. The full run made 6,000 native calls and checked 1,200 reference results, including 162 reference refusals. The eight-policy default took 3.68 seconds with the compilers cached. The full run took 12.81 seconds. [Qualification](results/xeon-8573c.json) · [All observations](results/measurements.json.gz)

The 24 relocatable objects and 24 stripped libraries matched byte for byte across the two shipping issuers. The unified compiler shortened each of the six emitted C units by 11 bytes. At 32 fallback types, its generic and explicitly shared forms emitted 22,529 and 6,259 C bytes respectively. Both forms produced identical linked text and stripped libraries at every policy count and optimization level. Clang++ produced the same six stripped images as Vive under Clang. At 32 fallbacks, GCC `-O3` produced 1,032 bytes of code and ordinary data from either Vive form, against 968 bytes for both G++ branch forms. These measurements cover artifact size and byte identity. [Per-issuer records](results/xeon-8573c.json) · [Original G++ branch controls](original/chain.tsv)

```sh
./benchmarks/bench study core-static-policy-size -- --profile original --products /tmp/vive-policy-objects
```
