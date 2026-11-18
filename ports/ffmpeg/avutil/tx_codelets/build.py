"""Build the scalar transforms registered by FFmpeg's three AVTX sample types."""
from pathlib import Path
from shutil import copyfile

from avutil.local_exports import archive_exports

HERE = Path(__file__).resolve().parent
FUSED = ("tx_fft_mdct_fused", "tx_fft_mdct_fused_init", "tx_fft_mdct_fused_map")
X86_FIXED = ("tx_fft_x86_fixed", "tx_fft_x86_setup")
X86_RADIX = ("tx_fft_x86_radix", "tx_fft_x86_radix_synth")
X86_PFA = ("tx_x86_fft15", "tx_x86_pfa15", "tx_x86_pfa15_scatter", "tx_x86_pfa15_map", "tx_x86_pfa15_init")
SAMPLES = (("float", "f32"), ("double", "f64"), ("int32", "q31"))

# The first tuple names routines instantiated for each sample type. The second
# names numerical-format-independent routines that every template calls.
FAMILIES = {
    "radix": (("tx_fft_pow2",), ()),
    "factors": (("tx_fft_factor",), ()),
    "direct": (("tx_fft_direct", "tx_fft_exp"), ()),
    "tables": (("tx_fft_table", "tx_fft_tables"), ()),
    "permutation": ((), ("tx_fft_gather", "tx_fft_cycles", "tx_fft_flatten")),
    "execute": (("tx_fft_permute", "tx_fft_pfa"), ()),
    "plan": (("tx_fft_init",), ()),
    "mdct_naive": (("tx_fft_mdct_naive_init", "tx_fft_mdct_naive_fwd", "tx_fft_mdct_naive_inv", "tx_fft_mdct_exp"), ()),
    "mdct_fft": (("tx_fft_mdct", "tx_fft_mdct_init"), ("tx_mdct_map", "tx_mdct_double_map")),
    "mdct_pfa": (("tx_fft_mdct_pfa", "tx_fft_mdct_pfa_init"), ("tx_mdct_pfa_embed",)),
    "full_imdct": (("tx_imdct_full",), ("tx_imdct_stage",)),
    "rdft": (("tx_fft_rdft_init", "tx_fft_rdft_table", "tx_fft_rdft"), ()),
    "dcst1": (("tx_fft_dcst1_init", "tx_fft_dcst1"), ()),
    "dct23": (("tx_fft_dct23_init", "tx_fft_dct23_table", "tx_fft_dct23_pre", "tx_fft_dct23_post"), ()),
}


def exports(family, suffixes):
    typed, shared = family
    return (*shared, *(f"{name}_{suffix}" for name in typed for suffix in suffixes))


CALLERS = tuple(
    (f"libavutil/tx_{name}", tuple(root for family in FAMILIES.values() for root in exports(family, [suffix])))
    for name, suffix in SAMPLES
)


def library(out, compiler, cc, runtime):
    out.mkdir(parents=True, exist_ok=True)
    for header in HERE.glob("*.h"):
        copyfile(header, out / header.name)
    std = runtime.parent / "std"
    numeric = HERE / "numeric.vive"
    rounding = std / "native/float_to_int.vive"
    floating = (numeric, HERE / "twiddle.vive", std / "ambient_f32.vive", std / "ambient_f64.vive", rounding)
    grants = {
        "radix": (numeric, HERE / "radix.vive"), "factors": (numeric, HERE / "x86_fft_numeric.vive", HERE / "factor_arithmetic.vive"),
        "direct": (*floating, HERE / "direct.vive"), "tables": (*floating, HERE / "tables.vive"),
        "plan": (*floating, HERE / "tables.vive", HERE / "plan.vive"),
        "execute": (HERE / "execute.vive",), "dcst1": (HERE / "dcst1.vive", numeric),
        "dct23": (*floating, HERE / "dct23.vive"), "rdft": (*floating, HERE / "rdft.vive"),
        "mdct_naive": (*floating, HERE / "mdct_naive.vive"), "mdct_fft": (numeric, HERE / "mdct_fft.vive", HERE / "mdct_rotation.vive"),
        "mdct_pfa": (HERE / "mdct_pfa.vive", HERE / "mdct_fft.vive", HERE / "mdct_rotation.vive",
                     numeric, HERE / "x86_fft_numeric.vive", HERE / "factor_arithmetic.vive"),
    }
    suffixes = tuple(suffix for _, suffix in SAMPLES)
    groups = [(HERE / (module + ".vive"), exports(family, suffixes), grants.get(module, ()))
              for module, family in FAMILIES.items()]
    groups.append((HERE / "mdct_x86.vive", FUSED, (HERE / "mdct_x86.vive", HERE / "x86_fft_numeric.vive", numeric)))
    for module, roots in (("x86_fft_kernel", X86_FIXED), ("x86_radix", X86_RADIX), ("x86_pfa", X86_PFA)):
        source = HERE / (module + ".vive")
        groups.append((source, roots, (source, HERE / "x86_fft_numeric.vive", numeric)))
    # IEEE conversion to Q31 uses the same native rounding leaf as FFmpeg's
    # llrintf, including its result for out-of-range gains.
    assembly = {source: (rounding,) for source, _, modules in groups if rounding in modules}
    # The DCT-III pre-rotation writes a component before it reloads its
    # coefficients. Preserve those scalar operations under directed rounding.
    pre_flags = {f"tx_fft_dct23_pre_{kind}": ("-fno-tree-slp-vectorize",) for kind in ("f32", "f64")}
    return archive_exports(out, compiler, runtime, cc, "vive_tx_codelets.h", "libvive_tx_codelets.a",
                           groups, flags=("-fno-math-errno", "-fno-signed-zeros"),
                           asm_modules=assembly, root_flags=pre_flags)
