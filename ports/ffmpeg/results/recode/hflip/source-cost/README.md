# Compressed MPEG-4 hflip source cost

Adding `-vf hflip` to the two-worker recoder grew its five production C files by **2,471 bytes**, or **740 `o200k_base` / 732 `cl100k_base` tokens**. The comparison is commit `9e5bd7eff6890479ecba83b62c3e1c100e28e1a7` against its direct parent `58450412c838a3e33d4b22b0227e13429923bbc1`. The full commit changed 11 files, all under `ports/ffmpeg`. No Vive source or compiler file changed. [Raw file counts and changed paths](result.json)

| Production file | Net bytes | Net `o200k_base` | Net `cl100k_base` |
| --- | ---: | ---: | ---: |
| `encode/command.c` | 259 | 84 | 82 |
| `recode/host.c` | 1,610 | 490 | 485 |
| `recode/host.h` | 110 | 30 | 29 |
| `recode/parallel.c` | 389 | 107 | 107 |
| `recode/parallel.h` | 103 | 29 | 29 |
| **Total** | **2,471** | **740** | **732** |

The native adapter allocates independent output planes, copies frame properties, and invokes the existing checked `hflip_row` on each visible row. It replaces the original frame contents only after every row succeeds. The complete reused `hflip.vive` file is 537 bytes and 159 / 160 tokens and contributes zero to the incremental count. The five-file total includes diagnostics compiled into these sources. Its new `trace_frame("hflip", f, 0)` line counts as 36 bytes and 12 / 12 tokens when tokenized alone. [Checked row](../../../../hflip.vive) · [Frame adapter](../../../../recode/host.c) · [Independent row count](../plane-views/results.json)

| Commit scope | Files | Net bytes | Net `o200k_base` | Net `cl100k_base` |
| --- | ---: | ---: | ---: | ---: |
| Production C and headers | 5 | 2,471 | 740 | 732 |
| Tests and trace-checking scripts | 4 | 11,328 | 3,049 | 3,025 |
| Documentation | 2 | 1,585 | 312 | 310 |

Net tokens are the difference between the complete before and after file counts, including comments and whitespace. Separately tokenizing the added and removed production line chunks gives **884 / 874 added** and **143 / 141 removed**. Tokens can span an edit boundary, so these chunk counts need not subtract to the whole-file net. The raw report lists both methods for every file. [Shared counting code](../../authoring/count.py)

Reproduce from the repository root with Python and tiktoken 0.13.0.

```sh
python3 ports/ffmpeg/results/recode/hflip/source-cost/count.py \
  --out /tmp/vive-recode-hflip-source-cost.json
cmp /tmp/vive-recode-hflip-source-cost.json \
  ports/ffmpeg/results/recode/hflip/source-cost/result.json
```
