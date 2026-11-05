# Open-policy request/reply in a real pthread application

The public C82 compiler and the historical open-method compiler emit identical C for the two procedures. Rebuilding both optimization settings with Clang 18.1.3 on a Xeon 8573C reproduces all four archived executables byte for byte. Each linked process runs the original successful and refused requests and checks all six output words.

| Compiler | Paired C | Query C | Whole nativeC ELF | Speed ELF / text | Size ELF / text |
|---|---:|---:|---:|---:|---:|
| Public C82 | 12,916 | 10,599 | 40,316,416 | 14,640 / 3,453 | 14,632 / 2,278 |
| Open-policy trial | 12,916 | 10,599 | 40,339,152 | 14,640 / 3,453 | 14,632 / 2,278 |
| Before unification | 12,916 | 10,599 | 40,636,128 | 14,640 / 3,453 | 14,632 / 2,278 |
| After unification | 12,477 | 10,162 | 43,077,616 | 14,640 / 3,485 | 14,632 / 2,273 |

All quantities are bytes. Speed uses `-O3`. Size uses `-Oz -flto`. Both link the same uninstrumented caller and native pthread channel with function/data sections, dead-section removal and stripping. C82 and both unification issuers receive the concrete policy selected by each client. The historical open compiler admits the qualified declaration itself.

Post-unification generates 876 fewer bytes of C. Cross-linking the four pairs of checked units assigns both native text changes to the paired-request unit. At `-O3`, its private worker grows from 1,051 to 1,079 bytes and the linked text grows by 32 bytes. At `-Oz -flto`, the same unit saves five linked text bytes. Replacing the query unit alone changes neither extent.

The before compiler puts the left call on the new pthread and runs the right call inline. The after compiler puts the right call on the new pthread and runs the left inline. Restoring the four changed dispatch lines in the post-unification paired worker recreates the entire pre-unification executable at both settings, with the same success and refusal outputs. [Before lowering](https://github.com/vive-code-lang/vive/blob/b5df8260c36f9208b1617c1a51c9fc84aace0bed/core/Vive/Values/Native/Instructions.lean#L145-L163) · [After lowering](https://github.com/vive-code-lang/vive/blob/c6014b6e7f871be52ec9aa92c9cd40fdcb63eabd/core/Vive/Core/Native/Instructions.lean#L148-L180)

The prepared two-issuer default took 1.02 seconds. Check-only took 0.64 seconds. The original compiler and library topic commits are restored from the two source patches over public C82. [Replay commands](../../../../studies/core/request_reply/README.md) · [Original measurements, complete ELF sections and crossed link maps](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/benchmarks/results/2026-11-02-history/evidence/research/core-request-reply-products.json.gz)
