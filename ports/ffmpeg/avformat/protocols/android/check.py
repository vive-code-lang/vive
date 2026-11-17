"""Run stock and checked content:// URLs against an Android ContentProvider."""
import argparse
from pathlib import Path
import re
import sys
import tempfile

HERE = Path(__file__).resolve().parent
FIXTURE = HERE/'fixture'
PACKAGE = 'org.vive.ffmpeg.content'


sys.path.insert(0, str(HERE.parents[2]))
from android_fixture import cli_library, instrumentation_apk, run


def apk(work, build, ndk, sdk, jdk, platform, build_tools):
    binaries = next((ndk / 'toolchains/llvm/prebuilt').glob('*/bin'))
    wanted = {'vive_url_android_open', 'vive_url_android_mode'}
    libs = []
    for mode in ('stock', 'vive'):
        target = build / mode
        symbols = run(binaries / 'llvm-nm', '-u', target / 'libavformat/file.o')
        actual = {line.split()[-1] for line in symbols.splitlines() if line.split()} & wanted
        assert actual == (wanted if mode == 'vive' else set()), (mode, actual)
        libs.append(cli_library(target, mode, work, binaries, FIXTURE / 'observer.c'))
    return instrumentation_apk(work, FIXTURE, libs, sdk, jdk, platform, build_tools)


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('build',type=Path,help='configured arm64 Android stock/ and vive/ FFmpeg builds')
    p.add_argument('--sdk',type=Path,required=True);p.add_argument('--ndk',type=Path,required=True)
    p.add_argument('--jdk',type=Path,required=True);p.add_argument('--serial',required=True)
    p.add_argument('--platform',default='android-35');p.add_argument('--build-tools',default='35.0.0')
    args=p.parse_args()
    adb=[args.sdk/'platform-tools/adb','-s',args.serial]
    with tempfile.TemporaryDirectory() as temp:
        target=apk(Path(temp),args.build.resolve(),args.ndk,args.sdk,args.jdk,args.platform,args.build_tools)
        run(*adb,'install','-r',target)
        try:
            for operation in ('api','cli-read','cli-write'):
                rows=[]
                for mode in ('stock','vive'):
                    reply=run(*adb,'shell','am','instrument','-w','-e','mode',mode,'-e','operation',operation,PACKAGE+'/.Probe')
                    assert 'INSTRUMENTATION_CODE: -1' in reply and 'failure=' not in reply,reply
                    trace=next(line.partition('trace=')[2] for line in reply.splitlines() if 'trace=' in line)
                    rows.append(trace)
                assert rows[0]==rows[1],(operation,rows)
                if operation=='api':
                    trace=rows[0]
                    for field in ('no_vm=-','no_context=-','source=0,stream:0,fd:1,read:4.0b.12.19.20,seek:3,next:1.20',
                                  'pipe=0,stream:1,fd:1,read:4.00.01.7f.ff,seek:-','end:-541478725',
                                  'missing=-','unavailable=-','write=0,bytes:3','rw=0,bytes:1.1.55',
                                  'source=r','pipe=r','sink=w','source=rw'):
                        assert field in trace,(field,trace)
                else:assert rows[0].startswith('cli=0'),rows
            print('Android ContentResolver regular files, pipes, read/write modes, missing provider results, and both native FFmpeg CLI copies matched stock.')
        finally:
            run(*adb,'uninstall',PACKAGE)
if __name__=='__main__':main()
