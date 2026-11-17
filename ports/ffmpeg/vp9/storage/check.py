"""Exercise worker-table allocation failure in a configured FFmpeg build."""
import argparse
from pathlib import Path
import shlex
import subprocess
import tempfile


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('build', type=Path, help='FFmpeg build with the VP9 tile allocation correction')
    args = parser.parse_args()
    source = Path(__file__).with_name('worker_failure.c').resolve()
    with tempfile.TemporaryDirectory() as directory:
        exe = Path(directory) / 'vp9-worker-failure'
        recipe = ('include ffbuild/config.mak\nprobe:\n\t$(CC) $(CPPFLAGS) $(CFLAGS) -DHAVE_AV_CONFIG_H -DBUILDING_avcodec '
                  '-I. -Isrc -Isrc/libavcodec ' + shlex.quote(str(source)) + ' $(LDFLAGS) '
                  'libavcodec/libavcodec.a libavutil/libavutil.a $(EXTRALIBS-avcodec) $(EXTRALIBS-avutil) '
                  '$(EXTRALIBS) -o ' + shlex.quote(str(exe)) + '\n')
        subprocess.run(['make', '-sf', '-', 'probe'], input=recipe, text=True, cwd=args.build, check=True)
        subprocess.run([exe], check=True)


if __name__ == '__main__':
    main()
