# PCM24 AVCodec results

The original Mac SDK copy macro slowed 4,096-sample decoding to 2.219× stock. The direct C call took 1.010× stock inside the same registered FFmpeg codec. Both frozen Core issuers produced identical machine-code sections. The shipping checked decoder still had a larger Mac gap because its byte-offset loop did not vectorize. Using the validated element count recovered that cost in the actual AVCodec batch. [Complete fresh batches](qualification.json.gz) · [Fitted 24-bit map issue](https://github.com/vive-code-lang/vive/issues/108)

## Original registered programs

The original 16-pair and 18-triple schedules ran in their recorded order on Apple M5 Max and Xeon Platinum 8573C. Each host completed 344 batches and 4,392,192 timed AVCodec calls. Each process also checked 327,680 output samples, for 112,721,920 independently graded sample appearances per host. The Mac used the three original FFmpeg images and the unchanged C client. Its AVCodec symbols were resolved dynamically inside those images. The Linux source build used the original checked issuer and GCC 13.3 for both checked copy spellings. The two resulting Linux map code sections matched byte for byte.

| AVCodec batch | Archived Mac macro / stock | Fresh Mac macro / stock | Fresh Mac direct / stock | Fresh Xeon direct / macro |
| --- | ---: | ---: | ---: | ---: |
| Decode 160 | 1.223 | 1.214 | 1.055 | 1.000 |
| Decode 4,096 | 2.226 | 2.219 | 1.010 | 1.000 |
| Encode 160 | 1.004 | 1.024 | 1.006 | 1.008 |
| Encode 4,096 | 0.772 | 0.863 | 0.814 | 1.001 |

## Frozen compilers and checked element counts

Both frozen compilers accepted the original map. The post-unification input omits the retired storage import. The 346-byte decode and 311-byte encode text sections on Xeon matched across revisions. The corresponding 376-byte and 636-byte arm64 sections also matched. The Mac used Apple Clang 21 and Rust 1.96. Linux used Clang 18.1.3 and Rust 1.88. Seven pruned Mac FFmpeg libraries were rebuilt from the saved checked configure tree. The Mac compiled the checked C issued on Linux against the matching Core headers.

Each ratio below is a matched-block median. The range spans two independent 16-block seeds. The four-arm shipping and four-arm intervention schedules are separate. All 2,048 timed batches passed the original byte oracle.

| Host and direction | Samples | Post / pre | Post / Clang C++ | Post / Rust | Counted / post | Counted / Clang C++ | Counted / Rust |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| M5 Max decode | 160 | 0.954–0.990 | 1.295–1.310 | 1.355–1.393 | 0.795–0.841 | 0.937–1.011 | 1.028–1.036 |
| M5 Max decode | 4,096 | 1.003–1.007 | 4.986–5.114 | 3.112–3.139 | 0.239–0.242 | 0.960–1.023 | 0.658–0.665 |
| M5 Max encode | 160 | 0.962–1.011 | 0.957–1.015 | 0.982–1.000 | 0.957–0.959 | 0.972–1.079 | 1.026–1.040 |
| M5 Max encode | 4,096 | 0.996–1.013 | 1.004–1.020 | 0.724–0.757 | 0.984–0.990 | 0.934–0.972 | 0.676–0.679 |
| Xeon decode | 160 | 1.000–1.001 | 0.999–1.001 | 1.043–1.049 | 0.994–0.995 | 0.993–0.995 | 1.044–1.044 |
| Xeon decode | 4,096 | 0.999–1.004 | 1.007–1.010 | 1.164–1.165 | 0.992–0.993 | 0.997–0.998 | 1.150–1.154 |
| Xeon encode | 160 | 0.996–1.000 | 1.027–1.037 | 1.028–1.031 | 0.955–0.955 | 0.987–0.993 | 0.982–0.988 |
| Xeon encode | 4,096 | 0.999–1.002 | 1.137–1.151 | 1.135–1.141 | 0.862–0.863 | 0.996–0.996 | 0.988–0.993 |

The four-line C intervention keeps the checked input length, capacity, alias and result conditions, the scalar conversion and every byte load/store. It stops the loop after the element count already computed from input length. Apple Clang reports an uncountable loop for the shipping decoder and vectorizes the counted decoder at width 16. The full Mac 4,096-sample decode then takes 0.239–0.242× the shipping time. On Xeon, counted encode takes 0.862–0.863× shipping and reaches the Clang C++ and Rust times. Clang 18 declines to vectorize the counted Xeon decoder on cost grounds. It retains the roughly 15% Rust gap also present in the C++ control.

The Xeon instruction observer covers two 327,680-sample packet passes inside each public map. At 4,096 samples, counted decode used 5,913,120 guest instructions, down from 7,222,560, while Rust used 7,232,320. Counted encode used 5,257,440, down from 6,564,960. These are packet-export instruction counts. The wall-clock comparisons above include AVCodec dispatch, receive and output release. [Issue #108](https://github.com/vive-code-lang/vive/issues/108) · [Loop intervention](counted.py)
