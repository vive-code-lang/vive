"""Link a configured Android FFmpeg CLI into a native instrumentation fixture."""
import os
import re
import shlex
import subprocess
import sys
from zipfile import ZipFile, ZIP_STORED


def run(*cmd,cwd=None,env=None):
    result=subprocess.run(cmd,cwd=cwd,env=env,stdout=subprocess.PIPE,stderr=subprocess.PIPE,text=True)
    if result.returncode:
        sys.stderr.write(result.stderr)
        result.check_returncode()
    return result.stdout


def cli_library(target, mode, work, bin_dir, observer, link_flags=()):
    config=dict(line.split('=',1) for line in (target/'ffbuild/config.mak').read_text().splitlines() if '=' in line)
    cc=shlex.split(config['CC'])
    source=(target/config['SRC_PATH']).resolve()
    main=work/f'{mode}-main.o';probe=work/f'{mode}-probe.o';lib=work/f'lib{mode}.so'
    run(bin_dir/'llvm-objcopy','--redefine-sym','main=ff_android_cli_main',target/'fftools/ffmpeg.o',main)
    run(*cc,'-std=c17','-fPIC','-I',str(target),'-I',str(source),'-c',observer,'-o',probe)
    # Reuse the configured FFmpeg executable's real library order and target
    # flags. Only the output form and entry point change for instrumentation.
    commands=run('make','-n','-W','fftools/ffmpeg.o','V=1','ffmpeg_g',cwd=target)
    tokens=next(shlex.split(line) for line in commands.splitlines() if re.search(r' -o ffmpeg_g\b',line))
    tokens=[str(main) if arg=='fftools/ffmpeg.o' else arg for arg in tokens if arg not in ('-pie','-Wl,-pie')]
    tokens[tokens.index('ffmpeg_g')]=str(lib)
    tokens[1:1]=['-shared','-Wl,-Bsymbolic','-Wl,-z,max-page-size=16384', *link_flags, str(probe)]
    run(*tokens,cwd=target)
    return lib


def instrumentation_apk(work, fixture, libs, sdk, jdk, platform, build_tools):
    tools=sdk/'build-tools'/build_tools
    android=sdk/'platforms'/platform/'android.jar'
    classes=work/'classes';classes.mkdir()
    env=os.environ|{'JAVA_HOME':str(jdk),'PATH':str(jdk/'bin')+os.pathsep+os.environ['PATH']}
    run(jdk/'bin/javac','--release','8','-cp',android,'-d',classes,*fixture.glob('*.java'),env=env)
    run(tools/'d8','--min-api','26','--lib',android,'--output',work,*classes.rglob('*.class'),env=env)
    raw=work/'unsigned.apk';aligned=work/'test.apk'
    run(tools/'aapt2','link','--min-sdk-version','26','--target-sdk-version','33','-I',android,'--manifest',fixture/'AndroidManifest.xml','-o',raw)
    with ZipFile(raw,'a',compression=ZIP_STORED) as out:
        out.write(work/'classes.dex','classes.dex')
        for lib in libs:out.write(lib,'lib/arm64-v8a/'+lib.name)
    run(tools/'zipalign','-P','16','-f','4',raw,aligned)
    key=work/'debug.p12'
    run(jdk/'bin/keytool','-genkeypair','-keyalg','RSA','-keystore',key,'-storepass','android','-keypass','android',
        '-alias','fixture','-dname','CN=FFmpeg Android Fixture','-validity','2')
    run(tools/'apksigner','sign','--ks',key,'--ks-pass','pass:android',aligned,env=env)
    return aligned


