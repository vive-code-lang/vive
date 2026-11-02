# DVD subtitle packets and initialization

The client sends VobSub or PGS subtitles through FFmpeg 8.1.1’s registered DVD subtitle encoder. A second client opens the public codec at 720×576 and reads all 150 extradata bytes. The five builds cover repaired native C, the first checked field encoder, the full checked packet and a field-only C replacement inside that full packet. The registered object imports one, nine and eight checked roots in those three checked configurations.

```sh
python3 benchmarks/studies/ffmpeg/reservation_products/prepare.py build dvd-subtitle-callbacks --archive /path/to/n8.1.1.tar.gz
./benchmarks/bench study ffmpeg-port-dvd-subtitle-callbacks
./benchmarks/bench study ffmpeg-port-dvd-subtitle-callbacks -- --all --artifacts /tmp/dvd-subtitle-counters
```

The default counts one VobSub packet and the initializer. Use `--case dvd-full`, `--case pgs-first` or `--case pgs-full` to select a stream. Supply `--input dvd=/path/to/vobsub.idx` with its companion `.sub`, and `--input pgs=/path/to/pgs_sub.sup`, to reuse local media.

On the complete 74,581-byte VobSub output, the native packet executed 8,893,292 instructions, the checked packet 20,446,123, and the checked packet with the native field encoder 13,619,661. On the complete 7,014-byte PGS output those counts were 1,866,716, 4,331,120 and 3,553,469. The field replacement explains 59.1% and 31.6% of the respective checked packet gaps.

The whole checked initializer executed 3,706 instructions versus 16,109 in the repaired C initializer. The client records the original tracked string-copy request independently of the semantic comparison. Both whole implementations make zero such requests. Both field-stage initializers make one 151-byte request. Every run compares the complete packet or extradata output, and retains the native and instrumented observations separately. Incoming service costs are inclusive and may overlap inside a checked packet.

The provider sources, original C repairs and runtime headers are recoverable through `prepare.py stage dvd-subtitle-callbacks`. The default build compiles the pinned Core issuer, then emits and links every checked provider from those sources. The original field and packet snapshots are recorded in the study manifest. Use `--native-c /path/to/nativeC` to supply a prebuilt matching issuer. [Original counters](historical-linux.json.gz) · [Fresh counters](qualified-linux.json.gz) · [Registered imports](qualification.json)
