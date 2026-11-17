"""Compare registered source clocks, Hald layouts and color chart pixels."""
import argparse
from pathlib import Path
import subprocess


def compare(stock, surface):
    cases = [(s, 'framecrc') for s in ('nullsrc=size=18x10,format=gray','color=c=0x224488:size=19x13,format=rgb24',
        'testsrc=size=19x13','testsrc2=size=20x14','rgbtestsrc=size=19x13','yuvtestsrc=size=20x14',
        'colorspectrum=size=19x13','zoneplate=size=23x13','allrgb','allyuv')]
    cases += [(s+'=size=64x32','framecrc') for s in ('pal75bars','pal100bars','smptebars','smptehdbars')]
    cases += [(f'colorchart=preset={s}:patch_size=7x5,format=rgb24','nut') for s in ('reference','skintones')]
    for level in (2,3,6):
        for fmt in ('rgb24','bgr24','rgba','bgra','rgb48le','rgba64le','gbrp','gbrp9le',
                    'gbrp10le','gbrp12le','gbrp14le','gbrp16le','gbrap','gbrap16le'):
            cases.append((f'haldclutsrc=level={level},format={fmt}','nut'))
    for kind in ('black', 'white', 'all'):
        for dims in ('1x1', '1x9', '17x1', '32x9'):
            cases.append((f'colorspectrum=size={dims}:type={kind},format=gbrpf32le', 'nut'))
    for name in ('pal75bars', 'pal100bars', 'smptebars', 'smptehdbars'):
        for dims in ('8x4', '17x7', '61x35', '255x121'):
            cases.append((f'{name}=size={dims},format=yuv444p', 'nut'))
    for precision in (4, 10, 16):
        for fmt in ('yuv444p', 'yuv444p9le', 'yuv444p12le', 'yuv444p16le'):
            cases.append((f'zoneplate=size=63x37:precision={precision}:xo=-3:yo=5:to=-4:k0=-7:kx=5:ky=-9:'
                          f'kt=-3:kxt=1:kyt=-2:kxy=8:kx2=13:ky2=-6:kt2=4:ku=11:kv=-3,format={fmt}', 'nut'))
    for dims in ('17x65','64x64','91x105','257x161','640x192'):
        for fmt in ('yuv420p','yuv444p','rgb24','rgba'):
            cases.append((f'testsrc2=size={dims}:alpha=137,format={fmt}', 'framecrc'))
        for decimals in (0,2,4,8):
            cases.append((f'testsrc=size={dims}:decimals={decimals}', 'framecrc'))
    for fmt in ('rgb24','bgr24','rgba','argb','bgra','abgr','rgb48le','bgr48le','rgba64le','bgra64le',
                'x2rgb10le','x2bgr10le','gbrp','gbrap','gbrp9le','gbrp16le','gbrap10le','gbrap16le'):
        for mode in (0,1):
            cases.append((f'rgbtestsrc=size=23x11:co={mode},format={fmt}', 'nut'))
    for fmt in ('yuv444p','yuva444p','yuv444p9le','yuv444p16le','yuva444p10le','yuva444p16le',
                'yuv444p10msble','yuv444p12msble','vyu444','xv30le','v30xle','xv36le','xv48le',
                'ayuv64le','ayuv','vuya','vuyx','uyva','nv24','nv42','p410le','p412le','p416le'):
        cases.append((f'yuvtestsrc=size=23x11,format={fmt}', 'nut'))
    total = 0
    for graph,mux in cases:
        source,*rest=graph.split(',')
        source+=(':' if '=' in source else '=')+'rate=30000/1001:duration=0.1334:sar=7/5'
        graph=','.join([source,*rest])
        args=['-nostdin','-v','error','-bitexact','-f','lavfi','-i',graph,'-c:v','rawvideo','-threads','1',
              '-fps_mode','passthrough','-flags','+bitexact','-fflags','+bitexact','-f',mux,'-']
        expected,actual=(subprocess.check_output([prog,*args]) for prog in (stock,surface))
        if expected != actual:
            i=next((i for i,(x,y) in enumerate(zip(expected,actual)) if x!=y),min(len(expected),len(actual)))
            raise ValueError(f'{graph} first differs at byte {i}')
        total+=len(actual)
    return len(cases),total


if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('stock',type=Path)
    p.add_argument('surface',type=Path)
    a=p.parse_args()
    count,size=compare(a.stock,a.surface)
    print(f'{count} source graphs, {size} identical packet, timestamp and checksum bytes')
