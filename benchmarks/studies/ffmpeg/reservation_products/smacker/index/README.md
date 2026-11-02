# Smacker demux index

The registered `smacker_read_header` callback opens an original movie, reads its frame table and populates FFmpeg’s stream index. The control already includes the five checked demux components preceding the index. The selected object adds one checked index root. The client compares complete ffprobe stream JSON, counts instructions inside the header, and records the actual calls to the read, add and FFmpeg index services.

```sh
python3 benchmarks/studies/ffmpeg/reservation_products/prepare.py build smacker-index --archive /path/to/n8.1.1.tar.gz
./benchmarks/bench study ffmpeg-port-smacker-index
./benchmarks/bench study ffmpeg-port-smacker-index -- --all --input smacker=/path/to/the/original/films
```

The default opens the FATE wetlogo movie. The other two selectors accept `--input stereo=/path/to/20130402_vc-error_sound-clicks.smk` and `--input example=/path/to/example.smk`. For 100, 488 and 787 entries, checked minus prior was exactly 2,859, 13,723 and 22,095 instructions. This is 28 instructions per entry plus 59 per open. Both registrations invoked `av_add_index_entry` once per entry. The checked registration also invoked its read and add adapters once per entry and its index root once per open.

The fresh build combines the source-local registered translation unit with the original `77d7b769` checked providers. It imports 14 roots before the index change and 15 after. Absolute counts on the standalone release SDK differ slightly from the original two-origin profiles. All three per-film deltas, service counts and stream-JSON sizes agree. [Original profiles](historical-linux.json.gz) · [Fresh counters](qualified-linux.json.gz) · [Registered imports](qualification.json)
