# Four-channel E-AC-3 fixture

The 3,072-byte elementary stream contains two 1,536-sample periods at 48 kHz. Each period has an independent stereo frame and a dependent frame that adds back left and right channels. The test authors generated the audio with FFmpeg 8.1.1 from synthetic PCM. [Fixture](eac3-dependent.eac3)

Use two builds of the pinned FFmpeg source at `239f2c733de417201d7ad3b3b8b0d9b63285b2b1`. Use stock for the independent frames. Apply the fixture patch only to the second encoder. It writes the dependent stream type and channel map, and omits the independent-only converter exponent, synchronization and SNR fields. The regular encoder then writes the audio blocks and CRCs. The builds need the E-AC-3 encoder/decoder, raw PCM input/output and the E-AC-3 muxer/demuxer. [Fixture-only encoder patch](eac3-dependent.patch)

```sh
python3 ports/ffmpeg/bsf/fixtures/make_eac3_fixture.py \
  "$stock/ffmpeg" "$fixture_build/ffmpeg" "$work/eac3-dependent.eac3"
```

The generating host used Linux x86-64 and Clang 18.1.3. The script interleaves complete output frames from the two encoders, then requires the unmodified stock decoder to read both periods with CRC checking enabled. Stock reports four-channel `quad` for the compound and stereo for its extracted core. [Generator](make_eac3_fixture.py)
