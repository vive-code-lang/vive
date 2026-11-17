# Error messages

FFmpeg's tagged errors have stable messages. The remaining numbers are host errors. The Surface catalog supplies the tagged messages and the fallback errno catalog for systems without `strerror_r`. Its native table uses the target's FFmpeg and C errno constants.

`av_strerror` asks the system for localized errno text when that API is configured. If the system refuses, Surface writes the original signed error number into a generic message and preserves the system's return code. All paths respect the caller's capacity, including spaces too short for a complete number or terminating string.

Compare the public function's return code, resulting errno, destination bytes and surrounding untouched memory against the pinned stock build.

```sh
python3 ports/ffmpeg/avutil/compare_client.py ports/ffmpeg/avutil/errors/check.c --stock "$BUILD/stock" --vive "$BUILD/vive" --work /tmp/vive-error-check
```
