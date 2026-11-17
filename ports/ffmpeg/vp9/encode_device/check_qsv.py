"""Compare registered vp9_qsv encoders against an application-supplied Intel SDK session."""
import argparse
import difflib
from pathlib import Path
import shlex
import struct
import subprocess
import tempfile


SDK_CALLS = ('MFXQueryVersion', 'MFXVideoCORE_GetHandle', 'MFXVideoENCODE_Query',
             'MFXVideoENCODE_QueryIOSurf', 'MFXVideoENCODE_Init', 'MFXVideoENCODE_Reset',
             'MFXVideoENCODE_GetVideoParam', 'MFXVideoENCODE_EncodeFrameAsync',
             'MFXVideoCORE_SyncOperation', 'MFXVideoENCODE_Close')


def capture(build, label, output, include):
    source = Path(__file__).resolve().with_name('qsv_probe.c')
    exe = output / (label + '-qsv-probe')
    flags = ' '.join('-Wl,--wrap=' + name for name in SDK_CALLS)
    sdk_include = '-I' + shlex.quote(str(include.resolve())) if include else ''
    recipe = ('include ffbuild/config.mak\nprobe:\n\t$(CC) ' + sdk_include + ' $(CPPFLAGS) $(CFLAGS) '
              '-I. -I$(SRC_PATH) ' + shlex.quote(str(source)) + ' $(LDFLAGS) ' + flags + ' '
              'libavcodec/libavcodec.a libavutil/libavutil.a $(EXTRALIBS-avcodec) $(EXTRALIBS-avutil) '
              '$(EXTRALIBS) -o ' + shlex.quote(str(exe)) + '\n')
    subprocess.run(['make', '-sf', '-', 'probe'], input=recipe, text=True, cwd=build, check=True)
    trace = output / (label + '-qsv-submissions.txt')
    with trace.open('w') as log:
        subprocess.run([exe], stdout=log, check=True)
    return trace.read_text().splitlines(keepends=True)


def device_trial(build, label, output):
    """The installed dispatcher is never interposed in this separate FFmpeg process."""
    cmd = [build.resolve() / 'ffmpeg', '-hide_banner', '-loglevel', 'error', '-f', 'rawvideo',
           '-pixel_format', 'nv12', '-video_size', '64x64', '-framerate', '25', '-i', 'pipe:0',
           '-frames:v', '1', '-c:v', 'vp9_qsv', '-f', 'ivf', 'pipe:1']
    proc = subprocess.run(cmd, input=bytes(64 * 64 * 3 // 2), capture_output=True)
    (output / (label + '-dispatcher.log')).write_bytes(proc.stderr)
    if proc.returncode == 0:
        assert proc.stdout[:4] == b'DKIF' and proc.stdout[8:12] == b'VP90'
        assert len(proc.stdout) >= 44 and struct.unpack_from('<I', proc.stdout, 32)[0] == len(proc.stdout) - 44 > 0
        (output / (label + '-hardware.ivf')).write_bytes(proc.stdout)
        print(f'{label} original dispatcher emitted one VP9 frame ({len(proc.stdout) - 44} bytes)')
    else:
        print(f'{label} original dispatcher exited {proc.returncode}: ' + proc.stderr.decode().splitlines()[0])
    return proc.returncode


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('stock', type=Path, help='stock static FFmpeg build with vp9_qsv')
    parser.add_argument('checked', type=Path, help='checked build for the same SDK')
    parser.add_argument('--sdk-include', type=Path, help='directory containing mfxvideo.h')
    parser.add_argument('--records', type=Path, help='keep compiled probes, captured SDK calls and real-device results')
    parser.add_argument('--try-device', action='store_true', help='also invoke each unwrapped FFmpeg with its original dispatcher')
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as tmp:
        output = (args.records or Path(tmp)).resolve()
        output.mkdir(parents=True, exist_ok=True)
        builds = (('stock', args.stock), ('checked', args.checked))
        stock, checked = (capture(build, label, output, args.sdk_include) for label, build in builds)
        if stock != checked:
            raise SystemExit(''.join(difflib.unified_diff(stock, checked, 'stock', 'checked')))
        print(f'{len(checked)} registered sessions matched, including {sum(line.count(" packet/") for line in checked)} '
              'public packets, versioned SDK readback, tile controls, driver refusals, drain and close')
        if args.try_device:
            stock_status, checked_status = (device_trial(build, label, output) for label, build in builds)
            if stock_status != checked_status:
                raise SystemExit('Original dispatcher results differ')


if __name__ == '__main__':
    main()
