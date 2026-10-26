# Held-out MPEG-4 encoder

The two existing library forms replace 11 of 25 wrappers in the checked encoder boundary. They save 260 tokens under either tokenizer, or 11.3% of the boundary and 7.7% of the complete boundary plus scheduler. The scheduler still owns the send/receive order, retry, drain and cleanup decisions. These 260 tokens add to the 377 saved on the two earlier applications by the same definitions. [Earlier comparison](../README.md)

| Authored source | Bytes | o200k_base | cl100k_base |
| --- | ---: | ---: | ---: |
| Original codec boundary | 8,636 | 2,296 | 2,299 |
| Codec boundary using the forms | 7,889 | 2,036 | 2,039 |
| Original boundary + scheduler | 13,143 | 3,377 | 3,382 |
| Boundary using the forms + scheduler | 12,396 | 3,117 | 3,122 |
| Scheduler alone | 4,507 | 1,081 | 1,083 |
| Fourteen uncovered wrapper bodies alone | 4,200 | 1,180 | 1,182 |
| Two shared library definitions, counted once | 355 | 123 | 123 |

Four acquisitions create the input, output setup, empty frame and empty packet. Seven consuming wrappers free a shell or close an input, output or encoder. Twenty native leaves are declared. The exported scheduler reaches 19 because it does not use the standalone received-packet release operation. [Wrapper names and native leaf counts](results.json)

Four uncovered wrappers return the same native handle in a new typed state on both exits. Releasing a sent frame or dropping a populated frame returns a frame shell. Dropping a packet returns a packet shell. Finalizing a writer returns an ended output. These four bodies cost 240 tokens under each tokenizer, already included in the uncovered total. A consuming form cannot express them because the leaf retains the word on refusal as well as success. Canceling a send also returns the encoder, and writing a packet also returns the writer. Both operations remain explicit. [Checked source](https://github.com/vive-code-lang/vive/blob/d857e378f3ed3dfe55671739db659902c1de56ca/ports/ffmpeg/encode/codec.vive)

The replay reads the expander and the two unmodified definitions from `9f6f6f5` and the independent scheduler from `d857e378`. It replaces a wrapper only when the frozen form reproduces its complete ordinary source byte for byte. The frozen forms rejected three actual type/signature mismatches involving frame unref, a two-word retry ticket and encoder construction from a live input. Both arms checked as 49 procedures on compiler `4f00885`; export required a grant for the codec module. The generated C (24,451 bytes), Apple Clang optimized object (2,176 bytes) and ASan/UBSan object (5,888 bytes) matched byte for byte. This receipt covers source and code generation. The separate command oracle exercises the media behavior.

Run from the repository root with Python tiktoken, Clang and the archived Vive compiler.

```sh
python3 -B ports/ffmpeg/authoring/resource-forms/encode/replay.py
```

Use `--bin-dir` to select the exact compiler on a different machine and `--work` to retain the authored candidate, expanded sources, C and objects. The replay compares objects built at a common source pathname. [Replay source](replay.py)
