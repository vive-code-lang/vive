"""Run stock and checked content:// URLs against an Android ContentProvider."""
import argparse
import os
from pathlib import Path
import re
import shlex
import subprocess
import sys
import tempfile
from zipfile import ZipFile, ZIP_STORED

HERE = Path(__file__).resolve().parent
FIXTURE = HERE/'fixture'
PACKAGE = 'org.vive.ffmpeg.content'


def run(*cmd,cwd=None,env=None):
    result=subprocess.run(cmd,cwd=cwd,env=env,stdout=subprocess.PIPE,stderr=subprocess.PIPE,text=True)
    if result.returncode:
        sys.stderr.write(result.stderr)
        result.check_returncode()
    return result.stdout


def native(build,mode,work,bin_dir):
    target=build/mode
    config=dict(line.split('=',1) for line in (target/'ffbuild/config.mak').read_text().splitlines() if '=' in line)
    cc=shlex.split(config['CC'])
    source=(target/config['SRC_PATH']).resolve()
    wanted={'vive_url_android_open','vive_url_android_mode'}
    symbols=run(bin_dir/'llvm-nm','-u',target/'libavformat/file.o')
    actual={line.split()[-1] for line in symbols.splitlines() if line.split()} & wanted
    assert actual==(wanted if mode=='vive' else set()),(mode,actual)
    main=work/f'{mode}-main.o';probe=work/f'{mode}-probe.o';lib=work/f'lib{mode}.so'
    run(bin_dir/'llvm-objcopy','--redefine-sym','main=ff_android_cli_main',target/'fftools/ffmpeg.o',main)
    run(*cc,'-std=c17','-fPIC','-I',str(target),'-I',str(source),'-c',FIXTURE/'observer.c','-o',probe)
    # Reuse the configured FFmpeg executable's real library order and target
    # flags. Only the output form and entry point change for instrumentation.
    commands=run('make','-n','-W','fftools/ffmpeg.o','V=1','ffmpeg_g',cwd=target)
    tokens=next(shlex.split(line) for line in commands.splitlines() if re.search(r' -o ffmpeg_g\b',line))
    tokens=[str(main) if arg=='fftools/ffmpeg.o' else arg for arg in tokens if arg not in ('-pie','-Wl,-pie')]
    tokens[tokens.index('ffmpeg_g')]=str(lib)
    tokens[1:1]=['-shared','-Wl,-Bsymbolic','-Wl,-z,max-page-size=16384',str(probe)]
    run(*tokens,cwd=target)
    return lib


def apk(work,build,ndk,sdk,jdk,platform,build_tools):
    binaries=next((ndk/'toolchains/llvm/prebuilt').glob('*/bin'))
    libs=[native(build,mode,work,binaries) for mode in ('stock','vive')]
    tools=sdk/'build-tools'/build_tools
    android=sdk/'platforms'/platform/'android.jar'
    classes=work/'classes';classes.mkdir()
    env=os.environ|{'JAVA_HOME':str(jdk),'PATH':str(jdk/'bin')+os.pathsep+os.environ['PATH']}
    run(jdk/'bin/javac','--release','8','-cp',android,'-d',classes,*FIXTURE.glob('*.java'),env=env)
    run(tools/'d8','--min-api','26','--lib',android,'--output',work,*classes.rglob('*.class'),env=env)
    raw=work/'unsigned.apk';aligned=work/'test.apk'
    run(tools/'aapt2','link','--min-sdk-version','26','--target-sdk-version','33','-I',android,'--manifest',FIXTURE/'AndroidManifest.xml','-o',raw)
    with ZipFile(raw,'a',compression=ZIP_STORED) as out:
        out.write(work/'classes.dex','classes.dex')
        for lib in libs:out.write(lib,'lib/arm64-v8a/'+lib.name)
    run(tools/'zipalign','-P','16','-f','4',raw,aligned)
    key=work/'debug.p12'
    run(jdk/'bin/keytool','-genkeypair','-keyalg','RSA','-keystore',key,'-storepass','android','-keypass','android',
        '-alias','fixture','-dname','CN=FFmpeg Android Protocol Fixture','-validity','2')
    run(tools/'apksigner','sign','--ks',key,'--ks-pass','pass:android',aligned,env=env)
    return aligned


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
