"""Restore the exact RangeBounds source treatments and their original inputs."""
import json
from pathlib import Path
import subprocess

from benchmarks.toolchain_sources import build_issuer, issuer_lock, prepare_core, restore_program
from benchmarks.studies.core.pass_actor import build as build_pass_actor

HERE = Path(__file__).resolve().parent
BASE = 'c2220fc0a8'
PUBLISHED = '05d439b83'
BEFORE = 'b5df8260c36f9208b1617c1a51c9fc84aace0bed'
AFTER = 'c6014b6e7f871be52ec9aa92c9cd40fdcb63eabd'


def source_role(repo, cache, role, lake, source_only=False):
    pin = {'parent':BASE, 'before':BEFORE, 'after':AFTER}.get(role,BASE+'-range-'+role)
    source = {'base':BASE,'patch':HERE/(role+'.patch')} if role in ('first','indexed') else {}
    if role == 'slot-mask':
        pin,source = AFTER+'-slot-mask', {'base':AFTER,'patch':HERE/'occupied-small.patch'}
    if source_only:
        return prepare_core(repo,cache,pin,**source)
    return build_issuer(repo,cache,pin,lake,**source)


def pass_actor(repo, cache, role, core, lake):
    revision = {'before': BEFORE, 'after': AFTER, 'slot-mask':AFTER}.get(role, PUBLISHED)
    source = subprocess.check_output(['git','-C',repo,'show',
        revision+':core/bench/optimizer/value-ranges/planning/Pass.lean'],text=True)
    return build_pass_actor(cache/'pass'/role, core, package='range_planning_benchmark',
                            module='RangePass', program='rangePass', source=source, lake=lake)


def inputs(repo, cache, unified=False):
    directory = cache/'inputs'/('checked-'+AFTER[:9] if unified else 'original')
    config = json.loads((HERE/'inputs.json').read_text())
    generator = 'core/bench/optimizer/value-ranges/planning/generate.py'
    with issuer_lock(directory):
        output = directory/'generated'
        if not (output/'scan-32.vive').is_file():
            output.mkdir(parents=True,exist_ok=True)
            script = output/'generate.py'
            script.write_bytes(subprocess.check_output(['git','-C',repo,'show',PUBLISHED+':'+generator]))
            subprocess.run(['python3','-I','-S','-B',script,output],check=True)
            if unified:
                for path in output.glob('*.vive'):
                    path.write_text(path.read_text().replace('import storage\n',''))
        for group in config.values():
            for item in group.values():
                relative = item['path']
                source = directory/relative
                if not source.is_file():
                    revision = item.get('after_source',BASE) if unified else BASE
                    restore_program(repo,revision,relative,directory,unified=unified)
    return directory,config
