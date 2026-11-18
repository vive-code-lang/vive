"""Build the checked USAC frequency-domain reconstruction workers."""
from pathlib import Path
import shutil
from avutil.local_exports import archive_exports

HERE = Path(__file__).resolve().parent
SPECTRUM = ("usac_recon_noise", "usac_recon_scale", "usac_recon_plan")
STEREO = ("usac_recon_downmix", "usac_recon_stereo", "usac_recon_filter", "usac_recon_imag")


def groups():
    return [(HERE / name, roots, (HERE / name,)) for name, roots in
            (("spectrum.vive", SPECTRUM), ("stereo.vive", STEREO))]


def headers(link):
    for name in ("vive_usac_reconstruction.h", "vive_usac_reconstruction_adapter.h"):
        shutil.copyfile(HERE / name, link / name)


def library(link, compiler, cc, runtime):
    link.mkdir(parents=True, exist_ok=True)
    headers(link)
    return archive_exports(link, compiler, runtime, cc, "vive_usac_reconstruction.h",
                           "libvive_usac_reconstruction.a", groups())
