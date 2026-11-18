from vp9.windows.build import library
from . import Package

DXVA = 'libavcodec/dxva2_vp9'
D3D12 = 'libavcodec/d3d12va_vp9'
LEGACY_FLAGS = ('CONFIG_VP9_DXVA2_HWACCEL', 'CONFIG_VP9_D3D11VA_HWACCEL', 'CONFIG_VP9_D3D11VA2_HWACCEL')
D3D12_FLAG = 'CONFIG_VP9_D3D12VA_HWACCEL'
SLICE = ('vp9_dxva_slice', 'vp9_dxva_submit')

package = Package(
    'vp9-windows', 'vp9/windows/ffmpeg.patch', DXVA,
    ('vp9_dxva_picture', 'vp9_dxva_references', 'vp9_dxva_segments', 'vp9_dxva_payload'), library,
    ('--enable-decoder=vp9', '--enable-hwaccel=vp9_dxva2,vp9_d3d11va,vp9_d3d11va2,vp9_d3d12va'),
    caller_conditions=tuple((DXVA, flag) for flag in (*LEGACY_FLAGS, D3D12_FLAG)) + ((D3D12, D3D12_FLAG),),
    caller_features=tuple((DXVA, flag, SLICE) for flag in LEGACY_FLAGS) +
                    ((D3D12, D3D12_FLAG, (*SLICE, 'vp9_d3d12_profile')),),
)
