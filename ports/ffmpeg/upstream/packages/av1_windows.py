"""AV1 picture and slice submission for the four FFmpeg Windows accelerators."""
from av1.windows.build import library
from . import Package

DXVA = "libavcodec/dxva2_av1"
D3D12 = "libavcodec/d3d12va_av1"
LEGACY = tuple("CONFIG_AV1_" + api + "_HWACCEL" for api in ("DXVA2", "D3D11VA", "D3D11VA2"))
MODERN = "CONFIG_AV1_D3D12VA_HWACCEL"
SHARED = tuple("av1_windows_" + stage for stage in ("start", "slice", "submit", "finish", "close"))

package = Package(
    "av1-windows", "av1/windows/ffmpeg.patch", DXVA, ("av1_dx_picture",), library,
    ("--enable-decoder=av1", "--enable-hwaccel=av1_dxva2,av1_d3d11va,av1_d3d11va2,av1_d3d12va"),
    caller_conditions=tuple((DXVA, flag) for flag in (*LEGACY, MODERN)) + ((D3D12, MODERN),),
    caller_features=tuple((DXVA, flag, SHARED) for flag in LEGACY)
                    + ((D3D12, MODERN, (*SHARED, "av1_windows_init")),),
)
