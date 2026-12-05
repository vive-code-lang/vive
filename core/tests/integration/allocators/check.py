"""Exercise selected storage providers directly and across an opaque package."""
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
CORE = HERE.parents[2]
BIN = CORE / '.lake/build/bin'
POOL = HERE / 'pool.vive'
CLIENT = HERE / 'client.vive'


def refused(command, reason):
    result = subprocess.run(command, text=True, capture_output=True)
    assert result.returncode == 1 and reason in result.stderr, result.stderr


def check(work):
    run = [BIN / 'vive', 'run', CLIENT, 'inspect', '42']
    for flags, expected in [([], 50), (['--deny-allocation', '3'], 46)]:
        assert json.loads(subprocess.check_output([*run, *flags])) == {'status': 'ok', 'result': expected}
    export = [BIN / 'nativeC', 'export-many', '--interface', work / 'api.json']
    inspect = [*export, CLIENT, work, 'inspect', 'vive_inspect', 'put', 'vive_put']
    refused([*inspect, '--trust-foreign-module', CLIENT], "allocator 'pool_alloc'")
    grant = ['--trust-foreign-module', POOL]
    subprocess.run([*inspect, *grant], check=True)
    subprocess.run([*export, POOL, work, 'hidden', 'vive_hidden', 'chain', 'vive_chain', *grant], check=True)
    subprocess.run([*export, POOL, work, 'plain', 'vive_plain'], check=True)
    cc = [os.getenv('CC', 'clang'), '-std=c11', '-O2', '-DVIVE_PAYLOAD_ALIGNMENT=64', '-I', CORE / 'runtime',
          '-I', work, HERE / 'arena.c', '-o', work / 'probe']
    subprocess.run([*cc, *work.glob('*.c')], check=True)
    subprocess.run([work / 'probe'], check=True)

    def package(source, extra):
        directory = work / source.stem
        directory.mkdir()
        shutil.copy(source, directory)
        (directory / 'vive.toml').write_text(
            f'[package]\nname="{source.stem}"\nversion="1"\n'
            f'[[module]]\nname="{source.stem}"\nsurface=["{source.name}"]\n' + extra)
        return directory

    native = '[native]\ntrust=["pool@1/pool.vive"]\n'
    library = package(POOL, native)
    cli = [sys.executable, '-S', CORE.parent / 'vive', 'package']
    subprocess.check_output([*cli, 'pack', library, '--cache', work / 'producer-cache',
                             '--no-summaries', '-o', work / 'pool.vpkg'])
    shutil.rmtree(library)
    app = package(CLIENT, '[dependencies]\npool={artifact="../pool.vpkg"}\n'
                          '[exports]\n"client.temp"="vive_hidden"\n')
    build = [*cli, 'build', app, '--cache', work / 'consumer-cache', '--kind', 'static', '-o', work / 'client.a']
    refused(build, "requires host grant 'pool@1/pool.vive'")
    with (app / 'vive.toml').open('a') as f:
        f.write('"client.tree"="vive_chain"\n"client.control"="vive_plain"\n'
                '"client.inspect"="vive_inspect"\n"client.put"="vive_put"\n' + native)
    subprocess.check_output(build)
    subprocess.run([*cc, work / 'client.a'], check=True)
    subprocess.run([work / 'probe'], check=True)


def check_pins(work):
    library = work / 'pins'
    library.mkdir()
    source = shutil.copy(HERE / 'pins.vive', library)
    manifest = library / 'vive.toml'
    spec = """[package]
name = "pins"
version = "1"
sources = ["pins.vive"]
[dependencies]
std = { modules = ["slot_state", "acquire"] }
[exports]
finish = "vive_finish"
update = "vive_update"
update_inline = "vive_update_inline"
batch = "vive_batch"
claim_pair = "vive_claim_pair"
keep_pins = "vive_keep_pins"
"""
    manifest.write_text(spec)
    build = [sys.executable, '-S', CORE.parent / 'vive', 'package', 'build', library,
             '--cache', work/'pin-cache', '--kind', 'static', '-o', work/'pins.a', '--header', work/'pins.h']
    refused(build, "pins@1/pins.vive")
    manifest.write_text(spec + 'remember = "vive_remember"\nqueue = "vive_queue"\n'
                        '[native]\ntrust = ["pins@1/pins.vive"]\n')
    subprocess.check_output(build)
    subprocess.run([os.getenv('CC','clang'), '-std=c11', '-O2', '-I', CORE/'runtime', '-I', work,
                    HERE/'pins.c', work/'pins.a', '-o', work/'pins-test'], check=True)
    subprocess.run([work/'pins-test'], check=True)
    pin = Path(source)
    pin.write_text(pin.read_text().replace('release_page page:word', 'release_page page:word derive copy'))
    refused(build, 'without derive')


if __name__ == '__main__':
    with tempfile.TemporaryDirectory() as tmp:
        check(Path(tmp).resolve())
        check_pins(Path(tmp).resolve())
    print('Pooled storage retained its values, grants and matching releases after refusal and separate compilation.')
