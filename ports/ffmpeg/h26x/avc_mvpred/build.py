"""Build the shared AVC inter and skip motion-vector predictors."""
from pathlib import Path
from avutil.local_exports import NativeLibrary

HERE = Path(__file__).resolve().parent
SOURCE = HERE / "predict.vive"
ROOTS = ("avc_predict_vector", "avc_predict_pskip")
PROVIDER = NativeLibrary(HERE, "vive_avc_mvpred.h", "avc_mvpred_adapter.h",
                         "VIVE_AVC_MVPRED_LOCAL", "libvive_avc_mvpred.a", ((SOURCE, ROOTS, ()),))
if __name__ == "__main__":
    PROVIDER.main(__doc__)
