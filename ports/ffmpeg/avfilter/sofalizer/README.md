# SOFAlizer

FFmpeg's optional SOFAlizer renders a mono, stereo or multichannel source
through a measured SOFA head-related impulse response. Surface selects speaker
geometry, reads the chosen ear responses and propagation delays, and generates
the scaled time-domain or frequency-domain filters. Both processing modes
accept packed and planar floats. The renderer reuses the FIR reduction and
complex multiply from the headphone filter.

FFmpeg supplies AVFrame storage, scheduling facilities, channel layouts and AVTX.
Libmysofa supplies SOFA I/O and validation, measurement lookup, interpolation,
normalization, minimum-phase conversion and coordinate conventions. The combined
build qualifies the registration when its optional libmysofa dependency is enabled.

Build both FFmpeg controls with the same libmysofa. With a task-local install,
add its pkg-config directory to `PKG_CONFIG_PATH`, and its library directory to
the dynamic loader search path if the installation requires it.

```sh
export PYTHONPATH=ports/ffmpeg
python3 -m avfilter.sofalizer.build stock --out /tmp/sofalizer --archive /path/to/ffmpeg.tar.gz
python3 -m avfilter.sofalizer.build vive --out /tmp/sofalizer --archive /path/to/ffmpeg.tar.gz
python3 -m avfilter.sofalizer.check /tmp/sofalizer/stock/ffmpeg /tmp/sofalizer/vive/ffmpeg \
  /path/to/libmysofa/share/MIT_KEMAR_normal_pinna.sofa \
  /path/to/libmysofa/tests/CIPIC_subject_003_hrir_final.sofa \
  /path/to/libmysofa/tests/CIPIC_subject_003_hrir_final_itdInDelayField.sofa
```

The measured datasets are available in upstream
[libmysofa v1.3.2](https://github.com/hoene/libmysofa/tree/33974839677da7044ef5a70be7ad5550735aae6e).
The MIT KEMAR set covers normal-pinna responses. The CIPIC tests cover Subject 003 with timing in the impulse response and
the separate data-delay representation.
