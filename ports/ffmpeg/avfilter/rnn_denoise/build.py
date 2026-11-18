"""Build FFmpeg's registered RNNoise speech denoiser."""
from pathlib import Path
from shutil import copyfile

from avutil.local_exports import archive_exports
from bsf import annexb_build

HERE = Path(__file__).resolve().parent
ROOTS = {
    "model.vive": ('rnnoise_model_release', 'rnnoise_model_read'),
    "spectral.vive": ('rn_tables', 'rn_highpass', 'rn_window', 'rn_fft_pack', 'rn_fft_real', 'rn_bands', 'rn_interpolate', 'rn_gain_smooth', 'rn_gain_apply', 'rn_mix'),
    "features.vive": ('rn_dct_scale', 'rn_correlations', 'rn_log_bands', 'rn_cepstra', 'rn_pitch_coeff', 'rn_pitch_combine', 'rn_pitch_norm'),
    "channel.vive": ('rn_channel',),
    "frame.vive": ('rn_slice', 'rn_activate'),
    "network.vive": ('arnndn_network',),
    "pitch.vive": ('rn_pitch',),
}
FILTERS = "--enable-filter=arnndn"
COMPONENTS = (FILTERS, "--enable-filter=aformat,asetnsamples,asetpts,aresample,asendcmd",
              "--enable-demuxer=pcm_f32le,pcm_f64le", "--enable-decoder=pcm_f32le,pcm_f64le",
              "--enable-encoder=pcm_f32le,pcm_f64le", "--enable-muxer=pcm_f32le,pcm_f64le,framecrc")


def build_library(out, core, native, cc, flags, local):
    out.mkdir(parents=True, exist_ok=True)
    for header in HERE.glob("*.h"):
        copyfile(header, out / header.name)
    dsp = HERE.parents[1] / "avutil/float_dsp"
    copyfile(dsp / "float_dsp_features.h", out / "float_dsp_features.h")
    groups = [(HERE / file, roots, (HERE / file, dsp / "dot.vive") if file == "network.vive" else (HERE / file,))
              for file, roots in ROOTS.items()]
    asm = {HERE / "network.vive": tuple(dsp / name for name in ("dot.vive", "arm.vive", "rvv.vive"))}
    return archive_exports(out, native, core / "runtime", cc, "rnn_denoise.h", "libvive_rnn_denoise.a",
                           groups, ("-O3", "-fno-fast-math", "-fno-math-errno", "-fno-signed-zeros", *flags),
                           asm_modules=asm)


def library(out, native, cc, runtime):
    return build_library(out, runtime.parent, native, cc, (), False)


if __name__ == "__main__":
    args = annexb_build.options(HERE, __doc__)
    annexb_build.registered(args, HERE, COMPONENTS, build_library, version3=False, programs=("ffmpeg",))
